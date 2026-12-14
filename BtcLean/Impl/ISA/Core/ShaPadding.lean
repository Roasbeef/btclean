import BtcLean.Impl.ISA.Core.ShaBlocks

/-!
  # The SHA-256 pending suffix

  The receiver's length counts both compressed and buffered bytes.
  Its block storage only needs the suffix shorter than a block.

  Checked claims:
  * The pending byte count is the total count modulo 64.
  * Resuming from the compressed prefix and this suffix, padded
    for the full length, computes the specification's final state.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Sha256

/-- Write compresses this block-aligned prefix of the input. -/
def complete (bytes : List UInt8) := bytes.take (bytes.length / 64 * 64)

/-- At most 63 message bytes await padding. -/
def pending (bytes : List UInt8) := bytes.drop (bytes.length / 64 * 64)

/-- The byte counter determines the size of the live buffer prefix. -/
theorem pending_length (bytes : List UInt8) :
    (pending bytes).length = bytes.length % 64 := by
  rw [pending, List.length_drop]
  omega

/-- The terminating bit, zero padding and big-endian length depend
on the count of all message bytes. -/
def padding (n : Nat) :=
  0x80 :: List.replicate ((64 - (n + 9) % 64) % 64) (0 : UInt8) ++
    word64Bytes (UInt64.ofNat (n * 8))

/-- Resuming the state after Write on the padded pending suffix
produces the specification's SHA-256 state. -/
theorem resume (bytes : List UInt8) :
    rounds (rounds initialHash (complete bytes)) (pending bytes ++ padding bytes.length) =
      sha256State bytes := by
  have full : (complete bytes).length % 64 = 0 := by
    rw [complete, List.length_take]
    omega
  rw [← rounds_append _ _ _ full, ← List.append_assoc, complete, pending,
    List.take_append_drop]
  have padded : bytes ++ padding bytes.length = pad bytes := by
    simp only [pad, padding, List.append_assoc]
  rw [padded, rounds_pad]

end BtcLean.Impl.ISA.Core.Sha
