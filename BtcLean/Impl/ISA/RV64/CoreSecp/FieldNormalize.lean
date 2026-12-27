import BtcLean.Impl.ISA.RV64.CoreSecp.Code
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Normal
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # Reduction of field elements in Core on RV64

  Checked claims:
  * The linked functions reduce an element modulo the prime of the field.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The function `secp256k1_fe_impl_normalize`. -/
def feImplNormalize : Function where
  entry := 0x6a4db6
  number := 2
  objects := [{ reg := 10, words := 5, read := true, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := feImplNormalizeCode
  pools := [⟨0, 0x9b9b48, [.const 0xffffefffffc2e]⟩]
  callees := []
  joins := []

read_function feImplNormalize 2000

/-- The function `secp256k1_fe_impl_normalize_var`. -/
def feImplNormalizeVar : Function where
  entry := 0x6a4ec8
  number := 3
  objects := [{ reg := 10, words := 5, read := true, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := feImplNormalizeVarCode
  pools := [⟨0, 0x9b9b48, [.const 0xffffefffffc2e]⟩]
  callees := []
  joins := [(6967114, 6967162)]

read_function feImplNormalizeVar 2000

/-- The function `secp256k1_fe_impl_normalize_weak`. -/
def feImplNormalizeWeak : Function where
  entry := 0x6a4e6e
  number := 4
  objects := [{ reg := 10, words := 5, read := true, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := feImplNormalizeWeakCode
  pools := []
  callees := []
  joins := []

read_function feImplNormalizeWeak 2000

/-- The function gives an element with magnitude 1. -/
theorem feImplNormalizeWeak_weakens (F : Calls) : Weakens (feImplNormalizeWeak.extract.eval F) :=
  Weakens.of_check (last := 20) (by decide +kernel) (by decide +kernel)

private theorem outs_normalize : feImplNormalize.extract.outs =
    [.node 42, .node 43, .node 44, .node 45, .node 46] := by decide +kernel

private theorem outs_normalizeVar : feImplNormalizeVar.extract.outs =
    [.node 51, .node 53, .node 52, .node 49, .node 47] := by decide +kernel

/-- The function reduces an element. -/
theorem feImplNormalize_normalizes (F : Calls) : Normalizes (feImplNormalize.extract.eval F) := by
  refine Normalizes.of_check (last := 46) (near := [.node 26, .node 16, .node 15, .node 17,
    .node 20]) (by decide +kernel) (by decide +kernel) fun args w trace bound => ?_
  rw [outs_normalize]
  simp only [List.map_cons, List.map_nil, Operand.of] at bound ⊢
  have bound := Within.five bound (by decide)
  suffices _ ∧ _ from this.imp_right Within.of_five
  tape_cone trace [26, 16, 15, 17, 20] [42, 43, 44, 45, 46]
  simp only [wide, BtcLean.Secp256k1.fieldPrime, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
    at bound ⊢
  bv_decide

/-- The function reduces an element. -/
theorem feImplNormalizeVar_normalizes (F : Calls) :
    Normalizes (feImplNormalizeVar.extract.eval F) := by
  refine Normalizes.of_check (last := 53) (near := [.node 27, .node 15, .node 16, .node 19,
    .node 20]) (by decide +kernel) (by decide +kernel) fun args w trace bound => ?_
  rw [outs_normalizeVar]
  simp only [List.map_cons, List.map_nil, Operand.of] at bound ⊢
  have bound := Within.five bound (by decide)
  suffices _ ∧ _ from this.imp_right Within.of_five
  tape_cone trace [27, 15, 16, 19, 20] [51, 53, 52, 49, 47]
  simp only [wide, BtcLean.Secp256k1.fieldPrime, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
    at bound ⊢
  bv_decide

end BtcLean.Impl.ISA.RV64.CoreSecp
