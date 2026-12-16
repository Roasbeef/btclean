import BtcLean.Crypto.Sha256Blocks
import BtcLean.Impl.ISA.Spend.LegacyHashModeSource

/-!
  # Blockwise reductions for legacy signing messages

  A single kernel reduction of a nested transaction hash retains
  all intermediate compression terms. Splitting at 64 bytes lets
  the kernel check each state separately against the same digest.

  Checked claims:
  * The aligned prefix and suffix compute the original double SHA-256.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


open Sha256

/-- Absorbing one aligned block and then the remaining bytes
gives the hash state of the entire input. -/
theorem modeBlock {input : Array UInt32} {bytes : List UInt8} {out : Array UInt32}
    (next : Array UInt32) (full : 64 ≤ bytes.length)
    (first : absorb input (bytes.take 64) = next)
    (rest : absorb next (bytes.drop 64) = out) :
    absorb input bytes = out := by
  have aligned : (bytes.take 64).length % 64 = 0 := by
    rw [List.length_take, min_eq_left full]
  calc
    _ = absorb input (bytes.take 64 ++ bytes.drop 64) := by rw [List.take_append_drop]
    _ = absorb next (bytes.drop 64) := by rw [absorb_append _ _ _ aligned, first]
    _ = _ := rest

/-- The state after all padded message blocks and the final
32-byte hash determine the exact legacy digest. -/
theorem modeDigest {bytes expected : List UInt8} (out : Array UInt32)
    (main : absorb initialHash (pad bytes) = out)
    (last : sha256 (stateBytes out) = expected) :
    (Sighash.digest bytes).bytes = expected := by
  change sha256 (stateBytes (sha256State bytes)) = expected
  rw [sha256State_eq_absorb, main, last]

end BtcLean.Impl.ISA.Spend.LegacyHashExample
