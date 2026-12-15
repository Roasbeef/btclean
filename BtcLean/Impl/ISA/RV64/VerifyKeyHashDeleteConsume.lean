import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteTest

/-!
  # The only complete match in the linked deletion loop

  At offset two a match consists of the direct length byte and the
  20-byte hash. The two remaining opcodes cannot contain another copy.

  Checked claims:
  * A match advances the cursor from two to 23 and records one deletion.
  * Only the iterator slot changes, and the next size test takes the reader path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- Updating the eight-byte iterator does not change the local
result, its length or either input. -/
def skipHash (m : Memory) : Memory :=
  store64 m (deleteFrame + 64) (lockAt 23)

/-- The only possible deletion updates the iterator slot in the
private frame. -/
theorem skipHash_frame (m : Memory) :
    Framed m (skipHash m) (deleteFrame + 64) 8 :=
  fun _ _ gap => gap.read_store _ _

/-- The successful comparison skips 21 bytes, increments the count
and reaches the reader because the same pattern no longer fits. -/
theorem consumeHash
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Remaining r q 2 len 0)
    (bytes : q 10 = 21) (physical : q 16 = 21) (size : q 17 = 21) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 370, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 282 ∧ Remaining r t.regs 23 len 1 ∧
      t.mem = skipHash m) := by
  obtain ⟨⟨⟨top, gp, tp, pat, obj⟩, cur, count, cap, old, endAt, op⟩, _⟩ := regs
  rv_window mapped ex
  rw [cur, bytes, endAt]
  rv_stores mapped ex as saved with [top]
  rw [count, cap, physical, ite_eq_right (by decide)]
  rv_window saved ex
  rw [size, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, ⟨⟨⟨top, gp, tp, pat, obj⟩, rfl, rfl, cap, old, endAt, op⟩, rfl, rfl⟩,
    rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
