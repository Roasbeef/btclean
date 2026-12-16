import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactSites

/-!
  # The payload call of the linked RV64 count helper

  The marker call may overwrite every volatile register. The
  following instructions recover the count and receiver from x8
  and x9 and store just the selected payload width.

  Checked claims:
  * Each marker continuation passes the address of its own new store.
  * The argument length is exactly two or four as selected by the width.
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

/-- After the marker reply the helper stores the low two or four
bytes and calls Write with that address, receiver, length and link. -/
theorem compactPayload
    (mapped : Text.Mapped coreRV64WriteCompactSizeBase coreRV64WriteCompactSize m)
    (ex : TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size)
    (top : r 2 = countFrame nested) (count : r 8 = word n) (ctx : r 9 = context)
    (guard : r 18 = 0x6028) (large : 253 ≤ n) :
    CheckedArrives permissions ⟨firstLink n, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = payloadLink n ∧
      t.regs 2 = countFrame nested ∧ t.regs 10 = context ∧ t.regs 11 = payloadSlot n nested ∧
      t.regs 12 = word (payloadSize n) ∧ t.regs 18 = 0x6028 ∧ CountHeld r t.regs ∧
      t.mem = storeLE (payloadSize n) m (payloadSlot n nested) (word n)) := by
  cases nested <;> (
    unfold firstLink payloadLink payloadSlot payloadSize
    rw [ite_eq_right (Nat.not_lt.mpr large)]
    by_cases medium : n < 2 ^ 16
    · simp only [ite_eq_left medium]
      rv_window mapped ex
      rv_stores mapped ex as saved with [top, count]
      refine ⟨_, .refl, rfl, rfl, top, ctx, rfl, rfl, guard, ?_, rfl⟩
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      simp (disch := omega) only [put_apply, ite_eq_right]
    simp only [ite_eq_right medium]
    rv_window mapped ex
    rv_stores mapped ex as saved with [top, count]
    refine ⟨_, .refl, rfl, rfl, top, ctx, rfl, rfl, guard, ?_, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [put_apply, ite_eq_right])

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
