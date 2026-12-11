-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Version
import safecc.C.ImplDefined
import safecc.Target
import safecc.C.UB
import safecc.C.Types
import safecc.C.Integers
import safecc.C.Memory
import safecc.C.Syntax
import safecc.C.Interp
import safecc.C.Machine
import safecc.C.MachineEquiv
import safecc.C.Events
import safecc.Compiler.Behaviour
import safecc.Compiler.Source
import safecc.Compiler.Flat
import safecc.Compiler.Flatten
import safecc.Compiler.FlattenProof
import safecc.Compiler.Cfg
import safecc.Compiler.CfgGen
import safecc.Compiler.CfgSpec
import safecc.Compiler.CfgProof
import safecc.Compiler.Pipeline
import safecc.Compiler.Sel
import safecc.Compiler.Select
import safecc.Compiler.SelSim
import safecc.Compiler.SelArith
import safecc.Compiler.SelInstrLemmas
import safecc.Compiler.SelInstrCases
import safecc.Compiler.SelInstr
import safecc.Compiler.SelCorrect
import safecc.Compiler.SelStart
import safecc.Compiler.Loc
import safecc.Compiler.Allocate
import safecc.Compiler.AllocLive
import safecc.Compiler.AllocProof
import safecc.Compiler.Abi
import safecc.Compiler.CallConv
import safecc.Compiler.CallConvLayout
import safecc.Compiler.CallConvSim
import safecc.Compiler.CallConvProof
import safecc.Compiler.Raw
import safecc.Compiler.RawGrows
import safecc.Compiler.RawFrame
import safecc.Compiler.EraseRel
import safecc.Compiler.EraseAct
import safecc.Compiler.EraseStart
import safecc.Compiler.EraseProof
import safecc.Compiler.Stk
import safecc.Compiler.Stack
import safecc.Compiler.StackMem
import safecc.Compiler.StackAct
import safecc.Compiler.StackLay
import safecc.Compiler.StackRel
import safecc.Compiler.StackStep
import safecc.Compiler.StackCall
import safecc.Compiler.StackStart
import safecc.Compiler.StackProof
import safecc.Compiler.Agg
import safecc.Compiler.AggMem
import safecc.Compiler.AggRel
import safecc.Compiler.AggStep
import safecc.Compiler.AggSim
import safecc.Compiler.AggRun
import safecc.Compiler.AggProof
import safecc.Compiler.Frame
import safecc.Compiler.Registerise
import safecc.Compiler.RegMem
import safecc.Compiler.RegAct
import safecc.Compiler.RegProof
import safecc.Compiler.RegSim
import safecc.Compiler.RegStep
import safecc.Compiler.RegFrame
import safecc.Compiler.RegBlock
import safecc.Compiler.RegStmt
import safecc.Compiler.RegCorrect
import safecc.Compiler.RegStart
import safecc.Compiler.Kit
import safecc.C.Print
/-!
# safecc

This is the root of the verified library. Every declaration under `safecc`
must pass `lake lint`: no `unsafe`, `partial`, `opaque`, `@[extern]`,
`@[implemented_by]` or user axioms, and only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) may appear. See `CONTRIBUTING.md`.
-/
