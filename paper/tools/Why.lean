-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEnd

/-!
# Why the surface semantics rejects a translation unit

For the paper (`scripts/paper-numbers.sh`, `lake exe paper-fragment --why`).
Not part of the verified library, and not verified: a diagnostic twin of
`safecc.Front.Sem.lunit` that follows its structure (`lunitA`,
`lfunOk`, `litemsOk`, `lstmtOk`) and calls the same component checks
(`lfunDecl`, `lfileDecl`, `ldecl`, `ldeclOk`, `linitIOk`, `qty`, ...),
but on a rejection says which construct was the first rejected, at
which line, and a category for it.

Where an expression is rejected, it reports the innermost subexpression
that `qty` rejects while it accepts all of that subexpression's operands
(a bisection by operands); where all subexpressions are accepted, the
expression itself (its context: a condition, a `return`, an initializer).

The twin is checked against `lunit` itself: `why` returns `none` exactly
when `lunit` accepts (`Fragment.lean` reports a mismatch as the category
`twin-mismatch`).
-/

namespace Why

open safecc safecc.C safecc.Front safecc.Front.Sem

/-- A reason: the line of the source, a category and a detail. -/
structure Reason where
  line : Nat
  cat : String
  detail : String

/-! ## Printing, short -/

def specStr : Ast.Spec → String
  | .storage k | .prim k | .qual k | .func k => k
  | .su u tag _ => (if u then "union " else "struct ") ++ tag.getD "" ++ " {..}"
  | .suRef u tag => (if u then "union " else "struct ") ++ tag
  | .enum tag _ _ => "enum " ++ tag.getD "" ++ " {..}"
  | .enumRef tag => "enum " ++ tag
  | .typedefName x => x
  | .alignasT _ | .alignasE _ => "_Alignas(..)"

/-- Whether a keyword specifier `k` is among `ss`. -/
def kwIn (ss : List Ast.Spec) (k : String) : Bool :=
  ss.any fun s => match s with
    | .storage k' | .qual k' | .func k' | .prim k' => k' == k
    | _ => false

def specsStr (ss : List Ast.Spec) : String := " ".intercalate (ss.map specStr)

def opStr : Ast.BinOp → String
  | .mul => "*" | .div => "/" | .rem => "%" | .add => "+" | .sub => "-"
  | .shl => "<<" | .shr => ">>" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .eq => "==" | .ne => "!=" | .band => "&" | .bxor => "^" | .bor => "|"
  | .land => "&&" | .lor => "||"

def tokStr (t : Token) : String :=
  match t with
  | .int v _ => toString v
  | .char v _ => s!"'{v}'"
  | _ => "<lit>"

def tnStr : Ast.TypeName → String
  | .mk specs (.mk ptrs _) => specsStr specs ++ String.join (ptrs.map fun _ => "*")

/-- A short rendering of an expression, `depth` levels deep. -/
def exprStr : Nat → Ast.Expr → String
  | 0, _ => "…"
  | _ + 1, .ident x => x
  | _ + 1, .const t => tokStr t
  | _ + 1, .string _ => "\"…\""
  | n + 1, .paren e => "(" ++ exprStr n e ++ ")"
  | _ + 1, .generic .. => "_Generic(…)"
  | n + 1, .index a i => exprStr n a ++ "[" ++ exprStr n i ++ "]"
  | n + 1, .call f as => exprStr n f ++ "(" ++ ", ".intercalate (as.map (exprStr n)) ++ ")"
  | n + 1, .trailing _ as => ", ".intercalate (as.map (exprStr n))
  | n + 1, .member e ar f => exprStr n e ++ (if ar then "->" else ".") ++ f
  | n + 1, .postfix d e => exprStr n e ++ (if d then "--" else "++")
  | _ + 1, .compound tn _ _ => "(" ++ tnStr tn ++ "){…}"
  | n + 1, .prefix d e => (if d then "--" else "++") ++ exprStr n e
  | n + 1, .unary op e => op ++ exprStr n e
  | n + 1, .sizeofE e => "sizeof " ++ exprStr n e
  | _ + 1, .sizeofT tn => "sizeof(" ++ tnStr tn ++ ")"
  | _ + 1, .alignofT tn => "_Alignof(" ++ tnStr tn ++ ")"
  | n + 1, .cast tn e => "(" ++ tnStr tn ++ ")" ++ exprStr n e
  | n + 1, .binary op a b => exprStr n a ++ " " ++ opStr op ++ " " ++ exprStr n b
  | n + 1, .cond c a b => exprStr n c ++ " ? " ++ exprStr n a ++ " : " ++ exprStr n b
  | n + 1, .assign op l r => exprStr n l ++ " " ++ op ++ " " ++ exprStr n r
  | n + 1, .comma a b => exprStr n a ++ ", " ++ exprStr n b

def es (e : Ast.Expr) : String := exprStr 4 e

/-- The innermost subexpression of `e` that `iceT` does not take,
though it takes its operands. -/
def iceWhy (dm : DataModel) (σ : PEnv) : Ast.Expr → Ast.Expr
  -- `offsetof` as `<stddef.h>` expands it (`offAddr`, §7.19p3): the whole
  | e@(.cast _ (.unary "&" _)) => e
  | e@(.paren a) | e@(.unary _ a) | e@(.cast _ a) | e@(.sizeofE a) =>
    if (iceT dm σ a).isNone then iceWhy dm σ a else e
  | e@(.binary _ a b) =>
    if (iceT dm σ a).isNone then iceWhy dm σ a
    else if (iceT dm σ b).isNone then iceWhy dm σ b else e
  | e@(.cond c a b) =>
    if (iceT dm σ c).isNone then iceWhy dm σ c
    else if (iceT dm σ a).isNone then iceWhy dm σ a
    else if (iceT dm σ b).isNone then iceWhy dm σ b else e
  | e => e

def ctyStr : CType → String
  | .void => "void"
  | .int k => reprStr k
  | .float .float => "float"
  | .float .double => "double"
  | .float .longDouble => "long double"
  | .pointer _ t => ctyStr t ++ "*"
  | .array t n => ctyStr t ++ s!"[{n}]"
  | .composite k tag => (match k with | .struct => "struct " | .union => "union ") ++ tag
  | _ => "<type>"

/-! ## Expressions -/

/-- The operands of an expression that `qty` classifies itself. -/
def operands : Ast.Expr → List Ast.Expr
  | .paren e | .member e _ _ | .postfix _ e | .prefix _ e | .unary _ e | .sizeofE e
  | .cast _ e => [e]
  | .index a b | .binary _ a b | .assign _ a b | .comma a b => [a, b]
  | .cond c a b => [c, a, b]
  | .call (.ident _) as | .trailing _ as => as
  | .call f as => f :: as
  | .generic c as => c :: as.map fun | .mk _ e => e
  | _ => []

/-- A category for an expression that `qty` rejects though it accepts its
operands. -/
def exprCat (dm : DataModel) (σ : PEnv) : Ast.Expr → String × String
  | .string _ => ("expr:string-literal", "")
  | .const t =>
    match t with
    | .int .. | .char .. => ("expr:constant-out-of-range", "")
    | .float _ => ("expr:floating-constant", "")
    | _ => ("expr:other-constant", "")
  | .ident x =>
    match σ.ids x with
    | none => ("expr:identifier-not-in-scope", x)
    | some (.fn ..) => ("expr:function-designator", x)
    | some (.tdef ..) => ("expr:typedef-name", x)
    | some (.obj t _ _) => ("expr:object-type", x ++ " : " ++ ctyStr t)
    | some _ => ("expr:identifier-other", x)
  | .call (.ident f) args =>
    match σ.ids f with
    | none => ("expr:call-undeclared", f)
    | some (.fn _ r ts) =>
      if r == .void then ("expr:call-void-in-value-context", f)
      else if !scalarTy r then ("expr:call-returns-aggregate", f ++ " : " ++ ctyStr r)
      -- a call of a variadic function that `Ast.nameUnit` leaves alone
      else if ts.getLast? == some Elab.argsTy && !args.any isTrailing then ("expr:call-variadic", f)
      else if args.length != ts.length then ("expr:call-arity", f)
      -- a parameter that points to a type not complete at the call (`callCl`)
      else if !ts.all (objTy σ.tags) then
        ("expr:call-parameter-type", f ++ "(" ++ ", ".intercalate (ts.map ctyStr) ++ ")")
      else ("expr:call-argument-type", f ++ "(" ++ ", ".intercalate (ts.map ctyStr) ++ ")")
    -- a call through an object of a pointer-to-function type (callCl)
    | some (.obj t@(.pointer _ (.function r ts false)) _ _) =>
      if !objTy σ.tags t then ("expr:call-pointer-type", f ++ " : " ++ ctyStr t)
      else if r == .void then ("expr:call-void-in-value-context", f)
      else if !scalarTy r then ("expr:call-returns-aggregate", f ++ " : " ++ ctyStr r)
      else if args.length != ts.length then ("expr:call-arity", f)
      else ("expr:call-argument-type", f ++ "(" ++ ", ".intercalate (ts.map ctyStr) ++ ")")
    | some (.obj ..) => ("expr:call-of-object", f)
    | some _ => ("expr:call-other", f)
  -- a call through another expression (callCl)
  | .call f args =>
    match (qty dm σ f).map Cl.vt with
    | some t@(.pointer _ (.function r ts false)) =>
      if !objTy σ.tags t then ("expr:call-pointer-type", es f ++ " : " ++ ctyStr t)
      else if r == .void then ("expr:call-void-in-value-context", es f)
      else if !scalarTy r then ("expr:call-returns-aggregate", es f ++ " : " ++ ctyStr r)
      else if args.length != ts.length then ("expr:call-arity", es f)
      else ("expr:call-argument-type", es f ++ "(" ++ ", ".intercalate (ts.map ctyStr) ++ ")")
    | some t => ("expr:call-of-object", es f ++ " : " ++ ctyStr t)
    | none => ("expr:call-through-pointer", "")
  | .member e ar f =>
    match qty dm σ e with
    | some c =>
      match c.base ar with
      | some (.composite k tag, _) =>
        match σ.member? k tag f with
        | some (_, t, _) => ("expr:member-type", f ++ " : " ++ ctyStr t)
        | none =>
          match bfOf dm σ k tag f with
          | some _ => ("expr:bit-field-base", f)
          | none => ("expr:member-unknown", f)
      | _ => ("expr:member-base-type", ctyStr c.vt)
    | none => ("expr:member", f)
  | .assign op l r =>
    let sub := match qty dm σ l, qty dm σ r with
      | some cl, some cr => ctyStr cl.vt ++ " " ++ op ++ " " ++ ctyStr cr.vt
      | _, _ => ""
    match qty dm σ l with
    | some (.lv _ ⟨true, _⟩) => ("expr:assign-const", sub)
    | some (.lv t ⟨_, true⟩) => ("expr:assign-volatile", ctyStr t ++ ", " ++ sub)
    | some (.rv _) => ("expr:assign-rvalue", sub)
    | some (.lv (.array ..) _) => ("expr:assign-array", sub)
    | _ => ((if op = "=" then "expr:assign-types" else "expr:compound-assign-types"), sub)
  | .cast tn _ =>
    match ltyName σ.stags σ.tds tn with
    | none => ("expr:cast-type-name", tnStr tn)
    | some t => ("expr:cast-types", tnStr tn ++ " / " ++ ctyStr t)
  | .binary op a b =>
    match qty dm σ a, qty dm σ b with
    | some ca, some cb => ("expr:binary-operand-types", opStr op ++ " " ++ ctyStr ca.vt ++ ", " ++ ctyStr cb.vt)
    | _, _ => ("expr:binary", opStr op)
  | .cond .. => ("expr:conditional-types", "")
  | .comma .. => ("expr:comma", "")
  | .index .. => ("expr:index-types", "")
  | .unary op e =>
    match qty dm σ e with
    | some c => ("expr:unary-" ++ op, ctyStr c.vt)
    | none => ("expr:unary-" ++ op, "")
  | .prefix .. | .postfix .. => ("expr:incdec-types", "")
  | .sizeofE _ => ("expr:sizeof-expr", "")
  | .sizeofT tn | .alignofT tn => ("expr:sizeof-type", tnStr tn)
  | .compound tn _ _ => ("expr:compound-literal", tnStr tn)
  | .generic c as =>
    let why := match qty dm σ c with
      | none => "controlling expression"
      | some cc =>
        if genBit c cc then "bit-field"
        else match as.find? fun a => !genOk σ [a] with
          | some (.mk (some tn) _) => tnStr tn
          | _ => if (qtyGen dm σ as).any (·.2.isNone) then "association" else "value"
    ("expr:generic", why)
  -- the arguments after the named ones (`qtyTrail`)
  | .trailing _ as =>
    match as.find? fun a => !trailOk dm σ (qty dm σ a) with
    | some a => ("expr:variadic-argument", es a ++ (match qty dm σ a with
        | some c => " : " ++ ctyStr c.vt
        | none => ""))
    | none => ("expr:variadic-arguments", "")
  | .paren _ => ("expr:paren", "")

/-- The innermost subexpression `qty` rejects whose operands it accepts,
if any. Depth-bounded. -/
def badSub (dm : DataModel) (σ : PEnv) : Nat → Ast.Expr → Option Ast.Expr
  | 0, _ => none
  | n + 1, e =>
    if (qty dm σ e).isSome then none
    else
      match (operands e).findSome? (badSub dm σ n) with
      | some e' => some e'
      | none => some e

/-- Why the expression `e`, in the context `ctx`, is rejected. -/
def exprWhy (dm : DataModel) (σ : PEnv) (line : Nat) (ctx : String) (e : Ast.Expr) : Reason :=
  match badSub dm σ 64 e with
  | some e' =>
    let (c, d) := exprCat dm σ e'
    { line, cat := c, detail := ctx ++ ": " ++ es e' ++ (if d.isEmpty then "" else " [" ++ d ++ "]") }
  | none =>
    let vt := match qty dm σ e with | some c => ctyStr c.vt | none => "?"
    { line, cat := "ctx:" ++ ctx, detail := es e ++ " : " ++ vt }

/-! ## Statements and block items -/

/-- Why a declaration in a block is rejected (`litemsOk`'s declaration
case), when it is not a declaration of an object. -/
def blockDeclCat (d : Ast.Decl) : String × String :=
  match d with
  | .assert .. => ("decl:static-assert", "")
  | .decl specs ds =>
    let s := specsStr specs ++ " " ++ ", ".intercalate (ds.filterMap (·.d.name?))
    if kwIn specs "static" &&
        !specs.any (fun x => match x with | .su .. | .alignasT _ | .alignasE _ => true | _ => false) then
      ("decl:block-static", s)
    else if kwIn specs "extern" then ("decl:block-extern", s)
    else if kwIn specs "register" then ("decl:register", s)
    else if kwIn specs "typedef" then ("decl:block-typedef", s)
    else if kwIn specs "volatile" then ("decl:volatile", s)
    else if specs.any (fun x => match x with | .alignasT _ | .alignasE _ => true | _ => false) then
      ("decl:alignas", s)
    else if ds.length > 1 then ("decl:several-declarators", s)
    else if specs.any (fun x => match x with | .su .. | .enum .. => true | _ => false) then
      ("decl:block-tag-definition", s)
    else if ds.any (fun d => match d.d with
        | .mk _ (.array (.array ..) _ _) => true | _ => false) then ("decl:multi-dim-array", s)
    else if ds.any (fun d => match d.d with
        | .mk _ (.func ..) => true | .mk _ (.paren _) => true | _ => false) then ("decl:declarator-form", s)
    else ("decl:other", s)

mutual
def stmtWhy (dm : DataModel) (σ : PEnv) (line : Nat) : Ast.Stmt → Option Reason
  | .expr none | .break | .continue | .goto _ | .return none => none
  | .expr (some e) => if peffOk dm σ e then none else some (exprWhy dm σ line "statement" e)
  | .return (some e) => if retOk dm σ e then none else some (exprWhy dm σ line "return" e)
  | .ifThen c t =>
    if !pcondOk dm σ c then some (exprWhy dm σ line "condition" c) else stmtWhy dm σ line t
  | .ifElse c t e =>
    if !pcondOk dm σ c then some (exprWhy dm σ line "condition" c)
    else (stmtWhy dm σ line t).or (stmtWhy dm (tagsS dm σ t) line e)
  | .while c b =>
    if !pcondOk dm σ c then some (exprWhy dm σ line "condition" c) else stmtWhy dm σ line b
  | .doWhile b c =>
    if !pcondOk dm (tagsS dm σ b) c then some (exprWhy dm (tagsS dm σ b) line "condition" c)
    else stmtWhy dm σ line b
  | .for i c st b =>
    match i.filter (!peffOk dm σ ·), c.filter (!pcondOk dm σ ·), st.filter (!peffOk dm σ ·) with
    | some e, _, _ => some (exprWhy dm σ line "for-init" e)
    | _, some e, _ => some (exprWhy dm σ line "condition" e)
    | _, _, some e => some (exprWhy dm σ line "for-step" e)
    | none, none, none => stmtWhy dm σ line b
  | .compound items => itemsWhy dm σ.enter items
  | .forDecl d c st b =>
    let loop (σ1 : PEnv) : Option Reason :=
      match c.filter (!pcondOk dm σ1 ·), st.filter (!peffOk dm σ1 ·) with
      | some e, _ => some (exprWhy dm σ1 line "condition" e)
      | _, some e => some (exprWhy dm σ1 line "for-step" e)
      | none, none => stmtWhy dm σ1 line b
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, k, none) =>
      if !ldeclOk dm σ.enter x t then some { line, cat := "decl:object-type", detail := x ++ " : " ++ ctyStr t }
      else if !lnewOk dm σ.tags t then
        some { line, cat := "decl:bit-fields-no-initializer", detail := x }
      else loop (σ.enter.bind x (.obj t k default))
    | some (x, t, k, some i) =>
      let T := ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)
      if !ldeclOk dm σ.enter x T then some { line, cat := "decl:object-type", detail := x ++ " : " ++ ctyStr T }
      else if !linitDOk dm (σ.enter.bind x (.obj t k default)) x T i then
        match i with
        | .expr e => some (exprWhy dm (σ.enter.bind x (.obj t k default)) line "initializer" e)
        | .list .. => some { line, cat := "init:list", detail := x }
      else loop (σ.enter.bind x (.obj T k default))
    | none =>
      let (c, s) := blockDeclCat d
      some { line, cat := "stmt:for-declaration-" ++ c, detail := s }
  | .labeled _ b | .default b => stmtWhy dm σ line b
  | .case e b =>
    if (caseVal dm σ.ecs e).isNone then some { line, cat := "stmt:case-label", detail := es e }
    else stmtWhy dm σ line b
  | .switch c b =>
    if (swKind dm σ c).isNone then some (exprWhy dm σ line "switch" c)
    else (stmtWhy dm σ line b).or
      -- the labels of the statement are distinct (`lswOk`, §6.8.4.2p3)
      (if lswOk dm σ c b then none
       else if ((swKind dm σ c).map fun k =>
           decide (((swLabels dm k σ b).filter (· == .dflt)).length ≤ 1)).getD true then
         some { line, cat := "stmt:switch-case-twice", detail := "" }
       else some { line, cat := "stmt:switch-default-twice", detail := "" })

def itemsWhy (dm : DataModel) (σ : PEnv) : List Ast.BlockItem → Option Reason
  | [] => none
  | .stmt l s :: rest =>
    (stmtWhy dm σ l s).or (itemsWhy dm (tagsS dm σ s) rest)
  | .decl l d :: rest =>
    let obj (σ0 : PEnv) (x : String) (t : CType) (c : Qual) (i : Option Ast.Init) : Option Reason :=
      match i with
      | none =>
        if !ldeclOk dm σ0 x t then some { line := l, cat := "decl:object-type", detail := x ++ " : " ++ ctyStr t }
        else if !lnewOk dm σ0.tags t then
          some { line := l, cat := "decl:bit-fields-no-initializer", detail := x }
        else itemsWhy dm (σ0.bind x (.obj t c default)) rest
      | some i =>
        let T := ldim dm (σ0.ecsIn x) σ0.tags σ0.bits t (some i)
        if !ldeclOk dm σ0 x T then some { line := l, cat := "decl:object-type", detail := x ++ " : " ++ ctyStr T }
        else if !linitDOk dm (σ0.bind x (.obj t c default)) x T i then
          let σi := σ0.bind x (.obj t c default)
          match i with
          | .expr e => some (exprWhy dm σi l "initializer" e)
          | .list .. => some { line := l, cat := "init:list", detail := x ++ " : " ++ ctyStr T }
        else itemsWhy dm (σ0.bind x (.obj T c default)) rest
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, c, i) => obj σ x t c i
    | none =>
      match ltagItem dm σ d with
      | some (σ1, none) => itemsWhy dm σ1 rest
      | some (σ1, some (x, t, c, i)) => obj σ1 x t c i
      | none =>
        match lenumDecl dm σ d with
        | some σ1 => itemsWhy dm σ1 rest
        | none =>
          match ltdefDecl dm σ d with
          | some σ1 => itemsWhy dm σ1 rest
          | none =>
            match lstatItem dm σ d with
            | some σ1 => itemsWhy dm σ1 rest
            | none =>
              if lassertOk dm σ d then itemsWhy dm σ rest else
              -- an object with static storage duration (`lstatItem`)
              match lstatDecl dm σ d with
              | some (σ1, x, t, c, i) =>
                let T := ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i
                let σi := σ1.nextStat.bind x (.obj t c default)
                if !ldeclOk dm σ1 x T then
                  some { line := l, cat := "decl:object-type", detail := x ++ " : " ++ ctyStr T }
                else if !i.all (linitSOk dm σi T) then
                  match i with
                  | some (.expr e) => some (exprWhy dm σi l "initializer" e)
                  | _ => some { line := l, cat := "init:list", detail := x ++ " : " ++ ctyStr T }
                else if !alOk dm σ1.tags T (lstatAl dm σ d) then
                  some { line := l, cat := "decl:alignment", detail := x ++ " : " ++ ctyStr T }
                else some { line := l, cat := "init:static", detail := x }
              | none =>
                let (c, s) := blockDeclCat d
                some { line := l, cat := c, detail := s }
end

/-! ## Function definitions and file-scope declarations -/

def funWhy (dm : DataModel) (σ : PEnv) (line : Nat) (ret : CType) (params : List (String × CType))
    (consts : List String) (body : List Ast.BlockItem) : Option Reason :=
  if !lretTy σ.tags ret then some { line, cat := "fun:return-type", detail := ctyStr ret }
  else if params.length > 8 then some { line, cat := "fun:more-than-8-params", detail := "" }
  else if !decide (params.map (·.1)).Nodup then some { line, cat := "fun:param-names", detail := "" }
  else match params.find? (fun xt => !(valTy xt.2 && ldeclOk dm σ xt.1 xt.2)) with
    | some (x, t) => some { line, cat := "fun:param-type", detail := x ++ " : " ++ ctyStr t }
    | none =>
      itemsWhy dm (params.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 { const := consts.contains xt.1 } default))
        { σ with ret := ret, here := [] }) body

/-- Why the declarator of a function definition is rejected. -/
def funDeclCat (specs : List Ast.Spec) (d : Ast.Declarator) : String × String :=
  let s := specsStr specs ++ " " ++ (d.name?.getD "")
  if kwIn (lnoStatic specs) "static" then ("fundef:static", s)
  else if kwIn specs "inline" then ("fundef:inline", s)
  else if kwIn specs "_Noreturn" then ("fundef:noreturn", s)
  else match d with
    | .mk _ (.func _ _ true) => ("fundef:variadic", s)
    | .mk _ (.func _ [] _) => ("fundef:no-prototype", s)
    | .mk _ (.func _ _ _) => ("fundef:return-or-param-type", s)
    | _ => ("fundef:declarator", s)

/-- Why a declaration at file scope is rejected. -/
def fileDeclCat (d : Ast.Decl) : String × String :=
  match d with
  | .assert .. => ("file:static-assert", "")
  | .decl specs ds =>
    let s := specsStr specs ++ " " ++ ", ".intercalate (ds.filterMap (·.d.name?))
    let isFn := ds.any fun d => match d.d with | .mk _ (.func ..) => true | _ => false
    let rest := match specs with
      | .storage "static" :: ss => if isFn then specs else ss
      | _ => specs
    if kwIn rest "static" then
      (if isFn then "file:static-prototype" else "file:static-object", s)
    else if isFn then
      if ds.any (fun d => match d.d with | .mk _ (.func _ _ true) => true | _ => false) then
        ("file:variadic-prototype", s)
      else ("file:prototype", s)
    else if kwIn specs "typedef" then
      (if specs.any (fun x => match x with | .su .. => true | _ => false) then
        "file:typedef-struct-definition" else "file:typedef", s)
    else if specs.any isAl then ("file:alignas", s)
    else if kwIn specs "volatile" then ("file:volatile", s)
    else if kwIn specs "_Thread_local" then ("file:thread-local", s)
    else if specs.any (fun x => match x with | .su .. => true | _ => false) then
      ("file:struct-definition", s)
    else if specs.any (fun x => match x with | .enum .. => true | _ => false) then
      ("file:enum-definition", s)
    else if ds.length > 1 then ("file:several-declarators", s)
    else ("file:object", s)

/-- Why the declaration of an object at file scope is rejected
(`lobjDecl`). -/
def objWhy (dm : DataModel) (ptrs : String → Pointer) (σ : PEnv) (line : Nat) (x : String) (t : CType)
    (c : Qual) (init : Option Ast.Init) : Reason :=
  let T := ldim dm (σ.ecsIn x) σ.tags σ.bits t init
  let σ' := σ.bind x (.obj t c (ptrs x))
  match σ.ids x with
  | some (.obj ..) => { line, cat := "file:redeclaration", detail := x }
  | some _ => { line, cat := "file:redeclaration-other", detail := x }
  | none =>
    if !ldeclOk dm σ x (if init.isSome then T else lfill T) then
      { line, cat := "decl:object-type", detail := x ++ " : " ++ ctyStr T }
    else if !init.all (linitSOk dm σ' T) then
      match init with
      | some (.expr e) => exprWhy dm σ' line "initializer" e
      | _ => { line, cat := "init:list", detail := x ++ " : " ++ ctyStr T }
    else if !init.all (lstaticOk σ.tags T) then { line, cat := "init:static", detail := x }
    else { line, cat := "file:name", detail := x }

/-- Why `lunitA` rejects the rest of a unit, following its structure. -/
def unitWhy (dm : DataModel) (frame : String → Nat) (ptrs : String → Pointer) :
    PEnv → List (LObj × Bool) → Ast.TransUnit → Reason
  | σ, os, [] =>
    match lfinish σ os with
    | some _ => { line := 0, cat := "unit:twin-accepts", detail := "" }
    | none => { line := 0, cat := "unit:extern-object-used", detail := "" }
  | σ, os, .decl l dcl :: rest =>
    match lprotoOf σ.stags σ.tds dcl with
    | some (x, ret, tys) =>
      if (σ.ids x).isNone && !lknown os x then
        match lunitA dm frame ptrs (σ.bind x (.fn x ret tys)) os rest with
        | none => unitWhy dm frame ptrs (σ.bind x (.fn x ret tys)) os rest
        | some r =>
          match r.1.lookup x with
          | some _ => { line := l, cat := "file:prototype-type-differs", detail := x }
          | none => { line := l, cat := "file:prototype-not-defined", detail := x }
      else if ldeclared σ x ret tys then unitWhy dm frame ptrs σ os rest
      else { line := l, cat := "file:prototype-redeclared", detail := x }
    | none =>
      match lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl with
      | some (x, t, c, init, ext) =>
        if ext && init.isNone && (σ.ids x).isNone && !lknown os x && !implName x &&
            rest.all (lextOnly x) then
          unitWhy dm frame ptrs σ (os ++ [(lextObj σ x t c, false)]) rest
        else if ext && init.isNone && (σ.ids x).isNone && lextKnown os x t c then
          unitWhy dm frame ptrs σ os rest
        else
        match lobjDecl dm ptrs σ os x t c init ext with
        | some (σ1, os1) => unitWhy dm frame ptrs σ1 os1 rest
        | none => objWhy dm ptrs σ l x t c init
      | none =>
        match ltagDecl dm σ dcl with
        | some (σ1, none) => unitWhy dm frame ptrs σ1 os rest
        | some (σ1, some (x, t, c, init)) =>
          match lobjDecl dm ptrs σ1 os x t c init false with
          | some (σ2, os2) => unitWhy dm frame ptrs σ2 os2 rest
          | none => objWhy dm ptrs σ1 l x t c init
        | none =>
          match lenumDecl dm σ dcl with
          | some σ1 =>
            if (lenumDeclIds dcl).all (fun y => (σ.ids y).isNone) &&
                (lenumDeclIds dcl).all (fun y => !lknown os y) then
              unitWhy dm frame ptrs σ1 os rest
            else { line := l, cat := "file:enum-redeclared", detail := "" }
          | none =>
            match lenumObj dm σ dcl with
            | some (σ1, (x, t, c, init)) =>
              match lobjDecl dm ptrs σ1 os x t c init false with
              | some (σ2, os2) => unitWhy dm frame ptrs σ2 os2 rest
              | none => objWhy dm ptrs σ1 l x t c init
            | none =>
            match ltdef dm σ dcl with
            | some (x, t, c) =>
              if (σ.ids x).isNone && !lknown os x || ltdefAgain σ x t c then
                unitWhy dm frame ptrs (σ.bind x (.tdef t c)) os rest
              else { line := l, cat := "file:typedef-redeclared", detail := x }
            | none =>
              match ltagTdef dm σ dcl with
              | some (σ1, x, t, c) =>
                unitWhy dm frame ptrs (σ1.bind x (.tdef t c)) os rest
              | none =>
                -- a static assertion that holds (`lassertOk`, §6.7.10)
                if lassertOk dm σ dcl then unitWhy dm frame ptrs σ os rest
                else
                -- an object with alignment specifiers (`lalObj`, §6.7.5)
                match lalObj dm ptrs σ os rest dcl with
                | some (σ1, os1) => unitWhy dm frame ptrs σ1 os1 rest
                | none =>
                match dcl with
                  | .assert e _ =>
                    if (iceT dm σ e).isSome then
                      { line := l, cat := "file:static-assert-fails", detail := es e }
                    else { line := l, cat := "file:static-assert", detail := es (iceWhy dm σ e) }
                  | _ =>
                    let (c, s) := fileDeclCat dcl
                    { line := l, cat := c, detail := s }
  | σ, os, .fn l specs d kr body :: rest =>
    if !kr.isEmpty then { line := l, cat := "fundef:old-style", detail := "" } else
    match lfunDecl dm σ.ecs σ.stags σ.tds (lnoStatic specs) d with
    | some (x, ret, params, consts) =>
      let σ' := σ.bind x (.fn x ret (params.map (·.2)))
      if !((σ.ids x).isNone && !lknown os x || ldeclared σ x ret (params.map (·.2))) then
        { line := l, cat := "fundef:redeclared", detail := x }
      else if implName x then { line := l, cat := "fundef:impl-name", detail := x }
      else
        let B := lfunStats dm ptrs σ' ret params consts body
        match funWhy dm (σ'.withStats ptrs B) l ret params consts body with
        | some r => r
        | none =>
          if !lstatsOk dm σ' os B then { line := l, cat := "fun:block-statics", detail := x }
          else if lfunOk dm (σ'.withStats ptrs B) ret params consts body then
            unitWhy dm frame ptrs (tagsF dm σ' params consts body) (os ++ B.map (·, true)) rest
          else { line := l, cat := "fun:twin-mismatch", detail := x }
    | none =>
      let (c, s) := funDeclCat specs d
      { line := l, cat := c, detail := s }

/-- Why the function definitions and the objects of a unit do not meet the
constraints `lunitOk` checks: in its order, with the name of the function or
the object. -/
def okWhy (dm : DataModel) (ptrs : String → Pointer) (r : List (String × LFun) × List LObj) :
    Reason :=
  let r0 (cat detail : String) : Reason := { line := 0, cat, detail }
  match r.1.find? fun p => !(lbodyOk p.2.ret p.2.params p.2.body) with
  | some p => r0 "unit:body-constraint" p.1
  | none =>
  match r.1.find? fun p => !(p.2.regs.all fun x => !lanyI (lampOf x) p.2.body) with
  | some p => r0 "unit:address-of-register-parameter" p.1
  | none =>
  match r.2.find? fun o => !(o.init.all (lconstI dm o.consts)) with
  | some o => r0 "init:not-constant" o.name
  | none =>
  if !lmainOk r.1 then r0 "unit:main" "" else
  match r.2.find? fun o => !(o.init.all (linitN dm ptrs (ltab dm r.2) o)) with
  | some o => r0 "init:undefined-constant" o.name
  | none =>
  match r.1.find? fun p => lanyI (ldevCast dm p.2.σ) p.2.body with
  | some p => r0 "unit:device-address" p.1
  | none =>
  match r.2.find? fun o => !(o.init.all fun i => !lanyIn (ldevCast dm o.σ) i) with
  | some o => r0 "unit:device-address" o.name
  | none => r0 "unit:twin-accepts" ""

/-- Why `lunit` rejects the unit `tu`; `none` if it accepts it. -/
def why (dm : DataModel) (frame : String → Nat) (ptrs : String → Pointer) (σ : PEnv)
    (tu : Ast.TransUnit) : Option Reason :=
  match lunit dm frame ptrs σ tu with
  | some _ => none
  | none =>
    if !ldeclOk dm (scratchObj (ptrs scratchId)).σ scratchId (.int .ullong) then
      some { line := 0, cat := "unit:scratch", detail := "" }
    else
      -- each declaration is of the fragment (`lunitA`), but not the unit
      -- (`lunitOk`)
      let σ0 := withScratch σ (ptrs scratchId)
      let os0 := [(scratchObj (ptrs scratchId), true)]
      match lunitA dm frame ptrs σ0 os0 (Ast.unitDecls tu) with
      | some r => some (okWhy dm ptrs r)
      | none => some (unitWhy dm frame ptrs (withScratch σ (ptrs scratchId))
        [(scratchObj (ptrs scratchId), true)] (Ast.unitDecls tu))

end Why
