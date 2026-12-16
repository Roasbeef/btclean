import BtcLean.Crypto.Sha256Blocks

/-!
  # Incremental SHA-256

  The intermediate state holds eight words and a partial block. Final padding
  uses the full byte count even though earlier blocks are no longer available.

  Checked claims:
  * The suffix fits a single block and its length is the byte count modulo 64.
  * Extending a stream requires only the saved state, the suffix and the new bytes.
  * Finalizing the stream gives exactly the whole-message SHA-256 digest.
-/

namespace BtcLean.Sha256

/-- The trailing bytes that have not completed a 64-byte block. -/
def pending (msg : List UInt8) : List UInt8 :=
  msg.drop (64 * (msg.length / 64))

/-- The bytes still pending are exactly the remainder modulo the block size. -/
theorem pending_length (msg : List UInt8) : (pending msg).length = msg.length % 64 := by
  rw [pending, List.length_drop]
  omega

/-- A pending prefix is shorter than one block. -/
theorem pending_lt (msg : List UInt8) : (pending msg).length < 64 := by
  rw [pending_length]
  omega

/-- Discarding previously compressed blocks does not affect which trailing bytes remain. -/
theorem pending_append (msg chunk : List UInt8) :
    pending (msg ++ chunk) = pending (pending msg ++ chunk) := by
  have len := pending_length msg
  unfold pending at *
  rw [List.length_append, List.length_append, len,
    ← List.drop_append_of_le_length (l₁ := msg) (l₂ := chunk)
      (show 64 * (msg.length / 64) ≤ msg.length by omega), List.drop_drop]
  congr 1
  omega

/-- The hash state after all full blocks of the message. -/
def running (msg : List UInt8) : Array UInt32 := absorb initialHash msg

/-- The empty stream has the eight SHA-256 initial words. -/
theorem running_nil : running [] = initialHash :=
  absorb_short _ _ (by decide)

/-- The running hash always occupies eight words. -/
theorem running_size (msg : List UInt8) : (running msg).size = 8 :=
  absorb_size _ _ rfl

/-- The new full blocks begin at the old pending bytes and end inside the new chunk. -/
theorem running_append (msg chunk : List UInt8) :
    running (msg ++ chunk) = absorb (running msg) (pending msg ++ chunk) := by
  let n := 64 * (msg.length / 64)
  have split : msg.take n ++ pending msg = msg := List.take_append_drop n msg
  have aligned : (msg.take n).length % 64 = 0 := by
    rw [List.length_take]
    dsimp [n]
    omega
  have whole := absorb_append initialHash _ (pending msg) aligned
  rw [split, absorb_short _ _ (pending_lt msg)] at whole
  have combined := absorb_append initialHash _ (pending msg ++ chunk) aligned
  rw [← List.append_assoc, split, ← whole] at combined
  exact combined

/-- SHA-256 appends a stop bit, enough zero bytes and the original bit length. -/
def padding (n : Nat) : List UInt8 :=
  0x80 :: List.replicate ((64 - (n + 9) % 64) % 64) 0 ++ word64Bytes (UInt64.ofNat (n * 8))

/-- Finalization compresses the pending bytes and padding using the total message length. -/
theorem sha256_eq_running (msg : List UInt8) :
    sha256 msg = stateBytes (absorb (running msg) (pending msg ++ padding msg.length)) := by
  have padded : pad msg = msg ++ padding msg.length := by
    simp only [pad, padding, List.append_assoc]
  rw [sha256, sha256State_eq_absorb, padded]
  exact congrArg stateBytes (running_append msg _)

end BtcLean.Sha256
