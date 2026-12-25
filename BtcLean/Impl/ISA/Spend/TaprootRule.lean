import BtcLean.Impl.ISA.Core.StackRow
import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Script.Spend.VerifyScript

/-!
  # The Taproot rule in the form that both machines use

  Checked claims:
  * Version 1 with a program of 32 bytes outside P2SH follows the Taproot
    rules when the flag is on.
  * The flag word has the TAPROOT bit exactly when the flag is on.
  * A witness with at most one item besides the annex and at least two items
    has two items, and the second is the annex. Its rule is the Schnorr check
    with the annex.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Core (StackRow)
open BtcLean.Impl.ISA.X86 (Eval.Consensus.argument)
open BtcLean.Script (SpendContext SpendError verifyTaproot verifyWitnessProgram)
open BtcLean.Script.Taproot (annex? annexTag stripAnnex)

variable {ctx : SpendContext} {flags : Script.Flags} {program : List UInt8}

/-- Version 1 follows the Taproot rules when the flag is on. -/
theorem taproot_eq {witness : List (List UInt8)} (size : program.length = 32) :
    verifyWitnessProgram flags ctx witness 1 program false =
      if flags.taproot then verifyTaproot flags ctx witness program else .ok () := by
  rw [verifyWitnessProgram, ite_eq_right (by decide), ite_eq_left ⟨rfl, size, rfl⟩]

/-- The flag word has the TAPROOT bit exactly when the flag is on. -/
theorem taprootBit : Eval.Consensus.argument flags &&& 131072#64 =
    if flags.taproot then 131072#64 else 0#64 := by
  have mask := (coreFlagWord_masks flags).2.2.2.2.2.2.1
  rw [Eval.Consensus.argument]
  generalize coreFlagWord flags = w at *
  generalize flags.taproot = on at *
  cases on <;> simp only [Bool.false_eq_true, ↓reduceIte] at mask ⊢ <;> bv_decide

/-- With at least two items and at most one besides the annex, there are two
items and the second one is the annex. -/
theorem oneBesides {row last : StackRow} {rest : List StackRow}
    (key : (stripAnnex ((row :: last :: rest).map StackRow.bytes)).length ≤ 1) :
    rest = [] ∧ last.bytes.head? = some 0x50 := by
  unfold stripAnnex at key
  split at key
  · rename_i has
    obtain ⟨a, is⟩ := Option.isSome_iff_exists.mp has
    simp only [List.length_dropLast, List.length_map, List.length_cons] at key
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨-, same, first⟩ := (Script.Taproot.annex?_eq_some_iff _ _).mp is
    simp only [List.map_cons, List.map_nil, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at same
    exact ⟨rfl, same ▸ first⟩
  · simp only [List.length_map, List.length_cons] at key
    omega

/-- The rule for one item and an annex. -/
theorem annexed_eq {row last : StackRow} (is : last.bytes.head? = some 0x50) :
    verifyTaproot flags ctx ([row, last].map StackRow.bytes) program =
      ctx.checkSchnorrSignature (some last.bytes) none row.bytes program := by
  have has : annex? ([row, last].map StackRow.bytes) = some last.bytes :=
    (Script.Taproot.annex?_eq_some_iff _ _).mpr ⟨by simp, by simp, is⟩
  simp only [verifyTaproot, stripAnnex, has, Option.isSome_some, ↓reduceIte]
  rfl

end BtcLean.Impl.ISA.Spend
