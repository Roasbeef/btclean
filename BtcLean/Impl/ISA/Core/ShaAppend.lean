import BtcLean.Impl.ISA.Core.ShaFinalize

/-!
  # Extending a buffered Core hash

  A second write may start in the middle of a block. Only the old
  pending bytes and the new argument have to be processed. The count
  stored in the receiver fixes exactly how many old bytes to read.

  Checked claims:
  * The uncompressed suffix agrees with that of the concatenated input.
  * Resuming compression gives the same complete blocks in the same order.
  * The receiver's count and occupied bytes recover the pending suffix.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Sha256

variable {m heap : Memory} {ctx src len : Word} {bytes input : List UInt8}

/-- Only the old remainder can contribute to the new remainder. -/
theorem pending_append (bytes input : List UInt8) :
    pending (bytes ++ input) = pending (pending bytes ++ input) := by
  have len := pending_length bytes
  unfold pending at *
  rw [List.length_append, List.length_append, len,
    ← List.drop_append_of_le_length (l₁ := bytes) (l₂ := input)
      (show bytes.length / 64 * 64 ≤ bytes.length by omega), List.drop_drop]
  congr 1
  omega

/-- The complete prefix of the longer message has the old full blocks
followed by the new complete blocks from the remainder and the input. -/
theorem complete_append (bytes input : List UInt8) :
    complete (bytes ++ input) = complete bytes ++ complete (pending bytes ++ input) := by
  have split (xs : List UInt8) : complete xs ++ pending xs = xs :=
    List.take_append_drop _ _
  have same : complete (bytes ++ input) ++ pending (bytes ++ input) =
      (complete bytes ++ complete (pending bytes ++ input)) ++ pending (bytes ++ input) := by
    rw [split, pending_append, List.append_assoc, split, ← List.append_assoc, split]
  exact List.append_cancel_right same

/-- Processing the newly complete blocks from the current state
exactly extends the hash of the original complete prefix. -/
theorem rounds_extend (bytes input : List UInt8) :
    rounds (rounds initialHash (complete bytes)) (complete (pending bytes ++ input)) =
      rounds initialHash (complete (bytes ++ input)) := by
  have aligned : (complete bytes).length % 64 = 0 := by
    rw [complete, List.length_take]
    omega
  rw [complete_append bytes input, rounds_append _ _ _ aligned]

/-- Read just the active bytes in the 64-byte buffer. -/
def bufferedBytes (m : Memory) (ctx : Word) : List UInt8 :=
  ShaReply.argument m (ctx + 32) (word ((readLE m (ctx + 96) 8).toNat % 64))

/-- The live receiver supplies the uncompressed suffix without any
assumption about the remaining buffer contents. -/
theorem Buffered.pendingBytes (h : Buffered m ctx bytes) :
    bufferedBytes m ctx = pending bytes := by
  have count : (readLE m (ctx + 96) 8).toNat = bytes.length := by
    rw [h.count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.fits]
  have fit : (pending bytes).length < 2 ^ 64 := by rw [pending_length]; omega
  rw [bufferedBytes, count, ← pending_length, ShaReply.reads rfl fit h.buffer]

end BtcLean.Impl.ISA.Core.Sha
