-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast

/-!
# Equality of syntax trees

`eqE` decides whether two expressions are the same syntax tree
(`eqE_iff`). The surface semantics uses it to find what it knows of an
expression of an initializer list (`Sem.tabQ`).
-/

namespace safecc.Front.Ast

mutual
/-- Whether two expressions are the same tree. -/
def eqE : Expr → Expr → Bool
  | .ident x, .ident y => x == y
  | .const x, .const y | .string x, .string y => x == y
  | .paren a, .paren b | .sizeofE a, .sizeofE b => eqE a b
  | .generic a x, .generic b y => eqE a b && eqG x y
  | .index a x, .index b y | .comma a x, .comma b y => eqE a b && eqE x y
  | .call a x, .call b y => eqE a b && eqL x y
  | .member a x f, .member b y g => eqE a b && x == y && f == g
  | .postfix x a, .postfix y b | .prefix x a, .prefix y b => x == y && eqE a b
  | .unary x a, .unary y b => x == y && eqE a b
  | .compound a x c, .compound b y d => eqT a b && eqIs x y && c == d
  | .sizeofT a, .sizeofT b | .alignofT a, .alignofT b => eqT a b
  | .cast a x, .cast b y => eqT a b && eqE x y
  | .binary o a x, .binary p b y => o == p && eqE a b && eqE x y
  | .assign o a x, .assign p b y => o == p && eqE a b && eqE x y
  | .cond a x u, .cond b y v => eqE a b && eqE x y && eqE u v
  | .trailing x a, .trailing y b => x == y && eqL a b
  | _, _ => false
termination_by structural a => a

/-- `eqE` on lists. -/
def eqL : List Expr → List Expr → Bool
  | [], [] => true
  | a :: x, b :: y => eqE a b && eqL x y
  | _, _ => false
termination_by structural a => a

/-- Whether two lists of generic associations are the same. -/
def eqG : List GenericAssoc → List GenericAssoc → Bool
  | [], [] => true
  | .mk (some t) a :: x, .mk (some u) b :: y => eqT t u && eqE a b && eqG x y
  | .mk none a :: x, .mk none b :: y => eqE a b && eqG x y
  | _, _ => false
termination_by structural a => a

/-- Whether two type names are the same. -/
def eqT : TypeName → TypeName → Bool
  | .mk s d, .mk s' d' => eqSs s s' && eqD d d'
termination_by structural a => a

/-- Whether two declaration specifiers are the same. -/
def eqSp : Spec → Spec → Bool
  | .storage x, .storage y | .prim x, .prim y | .qual x, .qual y | .func x, .func y
  | .enumRef x, .enumRef y | .typedefName x, .typedefName y => x == y
  | .su u t m, .su v s n => u == v && t == s && eqMs m n
  | .suRef u t, .suRef v s => u == v && t == s
  | .enum t i c, .enum s j d => t == s && eqNs i j && c == d
  | .alignasT a, .alignasT b => eqT a b
  | .alignasE a, .alignasE b => eqE a b
  | _, _ => false
termination_by structural a => a

/-- `eqSp` on lists. -/
def eqSs : List Spec → List Spec → Bool
  | [], [] => true
  | a :: x, b :: y => eqSp a b && eqSs x y
  | _, _ => false
termination_by structural a => a

/-- Whether two lists of member declarations are the same. -/
def eqMs : List StructDecl → List StructDecl → Bool
  | [], [] => true
  | .field s d :: x, .field s' d' :: y => eqSs s s' && eqDs d d' && eqMs x y
  | .assert e m :: x, .assert e' m' :: y => eqE e e' && m == m' && eqMs x y
  | _, _ => false
termination_by structural a => a

/-- Whether two lists of members' declarators are the same. -/
def eqDs : List StructDeclarator → List StructDeclarator → Bool
  | [], [] => true
  | .mk d (some w) :: x, .mk d' (some w') :: y => eqD d d' && eqE w w' && eqDs x y
  | .mk d none :: x, .mk d' none :: y => eqD d d' && eqDs x y
  | _, _ => false
termination_by structural a => a

/-- Whether two lists of enumerators are the same. -/
def eqNs : List Enumerator → List Enumerator → Bool
  | [], [] => true
  | .mk a (some v) :: x, .mk b (some w) :: y => a == b && eqE v w && eqNs x y
  | .mk a none :: x, .mk b none :: y => a == b && eqNs x y
  | _, _ => false
termination_by structural a => a

/-- Whether two declarators are the same. -/
def eqD : Declarator → Declarator → Bool
  | .mk p d, .mk q e => p == q && eqDD d e
termination_by structural a => a

/-- Whether two direct declarators are the same. -/
def eqDD : DirectDecl → DirectDecl → Bool
  | .none, .none => true
  | .ident x, .ident y => x == y
  | .paren a, .paren b => eqD a b
  | .array a q (some e), .array b r (some f) => eqDD a b && q == r && eqE e f
  | .array a q none, .array b r none => eqDD a b && q == r
  | .func a p v, .func b q w => eqDD a b && eqPs p q && v == w
  | _, _ => false
termination_by structural a => a

/-- Whether two lists of parameter declarations are the same. -/
def eqPs : List Param → List Param → Bool
  | [], [] => true
  | .mk s d :: x, .mk t e :: y => eqSs s t && eqD d e && eqPs x y
  | _, _ => false
termination_by structural a => a

/-- Whether two initializers are the same. -/
def eqI : Init → Init → Bool
  | .expr a, .expr b => eqE a b
  | .list x c, .list y d => eqIs x y && c == d
  | _, _ => false
termination_by structural a => a

/-- Whether two initializer lists are the same. -/
def eqIs : List InitItem → List InitItem → Bool
  | [], [] => true
  | .mk d i :: x, .mk e j :: y => eqGs d e && eqI i j && eqIs x y
  | _, _ => false
termination_by structural a => a

/-- Whether two lists of designators are the same. -/
def eqGs : List Designator → List Designator → Bool
  | [], [] => true
  | .index a :: x, .index b :: y => eqE a b && eqGs x y
  | .field a :: x, .field b :: y => a == b && eqGs x y
  | _, _ => false
termination_by structural a => a
end

/-- What the comparisons call the same is the same. -/
theorem eq_of_all :
    (∀ a b, eqE a b = true → a = b) ∧
    (∀ a b, eqIs a b = true → a = b) ∧
    (∀ a b, eqI a b = true → a = b) ∧
    (∀ a b, eqGs a b = true → a = b) ∧
    (∀ a b, eqT a b = true → a = b) ∧
    (∀ a b, eqD a b = true → a = b) ∧
    (∀ a b, eqDD a b = true → a = b) ∧
    (∀ a b, eqPs a b = true → a = b) ∧
    (∀ a b, eqSs a b = true → a = b) ∧
    (∀ a b, eqSp a b = true → a = b) ∧
    (∀ a b, eqNs a b = true → a = b) ∧
    (∀ a b, eqMs a b = true → a = b) ∧
    (∀ a b, eqDs a b = true → a = b) ∧
    (∀ a b, eqL a b = true → a = b) ∧
    (∀ a b, eqG a b = true → a = b) := by
  apply eqE.mutual_induct
  all_goals intros
  all_goals simp_all [eqE, eqL, eqG, eqT, eqSp, eqSs, eqMs, eqDs, eqNs, eqD, eqDD, eqPs, eqI, eqIs, eqGs]

mutual
theorem eqE_refl : ∀ a, eqE a a = true
  | .ident _ | .const _ | .string _ => by simp [eqE]
  | .paren a | .sizeofE a | .member a _ _ | .postfix _ a | .prefix _ a | .unary _ a => by
    simp [eqE, eqE_refl a]
  | .generic a x => by simp [eqE, eqE_refl a, eqG_refl x]
  | .index a b | .comma a b | .binary _ a b | .assign _ a b => by
    simp [eqE, eqE_refl a, eqE_refl b]
  | .call a x => by simp [eqE, eqE_refl a, eqL_refl x]
  | .compound t x _ => by simp [eqE, eqT_refl t, eqIs_refl x]
  | .sizeofT t | .alignofT t => by simp [eqE, eqT_refl t]
  | .cast t a => by simp [eqE, eqT_refl t, eqE_refl a]
  | .cond a b c => by simp [eqE, eqE_refl a, eqE_refl b, eqE_refl c]
  | .trailing _ x => by simp [eqE, eqL_refl x]

theorem eqL_refl : ∀ a, eqL a a = true
  | [] => rfl
  | a :: x => by simp [eqL, eqE_refl a, eqL_refl x]

theorem eqG_refl : ∀ a, eqG a a = true
  | [] => rfl
  | .mk (some t) a :: x => by simp [eqG, eqT_refl t, eqE_refl a, eqG_refl x]
  | .mk none a :: x => by simp [eqG, eqE_refl a, eqG_refl x]

theorem eqT_refl : ∀ a, eqT a a = true
  | .mk s d => by simp [eqT, eqSs_refl s, eqD_refl d]

theorem eqSp_refl : ∀ a, eqSp a a = true
  | .storage _ | .prim _ | .qual _ | .func _ | .enumRef _ | .typedefName _ | .suRef .. => by
    simp [eqSp]
  | .su _ _ m => by simp [eqSp, eqMs_refl m]
  | .enum _ i _ => by simp [eqSp, eqNs_refl i]
  | .alignasT t => by simp [eqSp, eqT_refl t]
  | .alignasE a => by simp [eqSp, eqE_refl a]

theorem eqSs_refl : ∀ a, eqSs a a = true
  | [] => rfl
  | a :: x => by simp [eqSs, eqSp_refl a, eqSs_refl x]

theorem eqMs_refl : ∀ a, eqMs a a = true
  | [] => rfl
  | .field s d :: x => by simp [eqMs, eqSs_refl s, eqDs_refl d, eqMs_refl x]
  | .assert e _ :: x => by simp [eqMs, eqE_refl e, eqMs_refl x]

theorem eqDs_refl : ∀ a, eqDs a a = true
  | [] => rfl
  | .mk d (some w) :: x => by simp [eqDs, eqD_refl d, eqE_refl w, eqDs_refl x]
  | .mk d none :: x => by simp [eqDs, eqD_refl d, eqDs_refl x]

theorem eqNs_refl : ∀ a, eqNs a a = true
  | [] => rfl
  | .mk _ (some v) :: x => by simp [eqNs, eqE_refl v, eqNs_refl x]
  | .mk _ none :: x => by simp [eqNs, eqNs_refl x]

theorem eqD_refl : ∀ a, eqD a a = true
  | .mk _ d => by simp [eqD, eqDD_refl d]

theorem eqDD_refl : ∀ a, eqDD a a = true
  | .none | .ident _ => by simp [eqDD]
  | .paren d => by simp [eqDD, eqD_refl d]
  | .array d _ (some e) => by simp [eqDD, eqDD_refl d, eqE_refl e]
  | .array d _ none => by simp [eqDD, eqDD_refl d]
  | .func d p _ => by simp [eqDD, eqDD_refl d, eqPs_refl p]

theorem eqPs_refl : ∀ a, eqPs a a = true
  | [] => rfl
  | .mk s d :: x => by simp [eqPs, eqSs_refl s, eqD_refl d, eqPs_refl x]

theorem eqI_refl : ∀ a, eqI a a = true
  | .expr e => by simp [eqI, eqE_refl e]
  | .list x _ => by simp [eqI, eqIs_refl x]

theorem eqIs_refl : ∀ a, eqIs a a = true
  | [] => rfl
  | .mk d i :: x => by simp [eqIs, eqGs_refl d, eqI_refl i, eqIs_refl x]

theorem eqGs_refl : ∀ a, eqGs a a = true
  | [] => rfl
  | .index e :: x => by simp [eqGs, eqE_refl e, eqGs_refl x]
  | .field _ :: x => by simp [eqGs, eqGs_refl x]
end

/-- `eqE` decides equality. -/
theorem eqE_iff {a b : Expr} : eqE a b = true ↔ a = b :=
  ⟨eq_of_all.1 a b, fun h => h ▸ eqE_refl a⟩

end safecc.Front.Ast
