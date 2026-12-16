import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactSites

/-!
  # The first RV64 CompactSize write call

  The linked helper stores a byte in one of three locals and passes
  that address to the loaded Write method. For a multi-byte count
  it saves the receiver in x9 before making the call.

  Checked claims:
  * Every bounded count reaches the exact first write site.
  * The selected link, slot, length, held registers and memory are
    the results of that execution.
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

private theorem other {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

/-- The width branch submits the count byte or the FD or FE marker
to the linked SHA method with the exact return link for this arm. -/
theorem compactFirst
    (mapped : Text.Mapped coreRV64WriteCompactSizeBase coreRV64WriteCompactSize m)
    (ex : TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size)
    (top : r 2 = countFrame nested) (count : r 8 = word n) (ctx : r 10 = context)
    (arg : r 11 = word n) (guard : r 18 = 0x6028) (width : n < 2 ^ 32) :
    CheckedArrives permissions
      ⟨coreRV64WriteCompactSizeBase + (if n < 253 then 156 else 36), r, m⟩ (fun t =>
        t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = firstLink n ∧
        t.regs 2 = countFrame nested ∧ t.regs 8 = word n ∧ (253 ≤ n → t.regs 9 = context) ∧
        t.regs 10 = context ∧ t.regs 11 = firstSlot n nested ∧ t.regs 12 = 1 ∧
        t.regs 18 = 0x6028 ∧ CountHeld r t.regs ∧
        t.mem = storeLE 1 m (firstSlot n nested) (firstByte n)) := by
  cases nested <;> (
    unfold firstLink firstSlot firstByte
    by_cases short : n < 253
    · simp only [ite_eq_left short]
      rv_window mapped ex
      rv_stores mapped ex as saved with [top, count]
      refine ⟨_, .refl, rfl, rfl, top, count, by omega, ctx, rfl, rfl, guard, ?_, rfl⟩
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      simp (disch := omega) only [other]
    simp only [ite_eq_right short]
    have val : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
    rv_window mapped ex
    rw [arg]
    by_cases medium : n < 2 ^ 16
    · rw [ite_eq_left (by simp [val]; omega)]
      simp only [ite_eq_left medium]
      rv_window mapped ex
      rv_stores mapped ex as saved with [top]
      refine ⟨_, .refl, rfl, rfl, top, count, fun _ => ctx, ctx, rfl, rfl, guard, ?_, rfl⟩
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      simp (disch := omega) only [other]
    rw [ite_eq_right (by simp [val]; omega)]
    simp only [ite_eq_right medium]
    rv_window mapped ex
    rw [ite_eq_right (by simp [arg, val]; omega)]
    rv_window mapped ex
    rv_stores mapped ex as saved with [top]
    refine ⟨_, .refl, rfl, rfl, top, count, fun _ => ctx, ctx, rfl, rfl, guard, ?_, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [other])

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
