import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactFrame

/-!
  # The RV64 count width test

  The helper uses a one-byte value up to 252. Larger counts first
  branch to a test against 65536. Both paths keep a copy in x8.

  Checked claims:
  * Checked execution saves the process guard and caller.
  * The first branch implements the exact 253 threshold.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {hash bytes : List UInt8} {ret : Word} {n : Nat}

/-- These callee saves stay in their registers throughout WriteCompactSize.
The remaining saved registers are restored from the local frame. -/
def CountHeld (r q : Nat → Word) : Prop :=
  ∀ j, j ∈ [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] → q j = r j

private theorem unmodified {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

/-- The CompactSize prologue saves the caller and guard, copies the
exact count into x8 and takes the short branch precisely below 253. -/
theorem compactStart
    (mapped : Text.Mapped coreRV64WriteCompactSizeBase coreRV64WriteCompactSize m)
    (ex : TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size)
    (top : r 2 = countTop nested) (ctx : r 10 = context)
    (arg : r 11 = word n) (width : n < 2 ^ 32)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64WriteCompactSizeBase, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase + (if n < 253 then 156 else 36) ∧
      t.regs 2 = countFrame nested ∧ t.regs 8 = word n ∧ t.regs 10 = context ∧
      t.regs 11 = word n ∧ t.regs 18 = 0x6028 ∧ CountHeld r t.regs ∧
      t.mem = countSave nested m r) := by
  cases nested <;> (
    change readLE m (coreRV64WriteCompactSizeBase + 12482494#64) 8 = _ at cell
    rv_window mapped ex
    rv_stores mapped ex as first with [top]
    refine ⟨access (by decide), ?_⟩
    simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
    refine ⟨access (by decide), ?_⟩
    rw [guard]
    rv_stores first ex as saved with []
    have val : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
    refine ⟨_, .refl, ?_, rfl, arg, ctx, arg, rfl, ?_, rfl⟩
    · rw [arg]
      by_cases small : n < 253
      · rw [ite_eq_left (by simp [val]; omega), ite_eq_left small]
        rfl
      rw [ite_eq_right (by simp [val]; omega), ite_eq_right small]
      rfl
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [unmodified])

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
