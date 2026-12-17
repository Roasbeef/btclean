import BtcLean.Crypto.Shrincs.Params

/-!
  # SHA-256 compressions of a SHRINCS verification

  The most SHA-256 compressions a SHRINCS verification takes, from the
  parameters of the scheme and the length of its hash inputs. The first
  block of every tweakable hash is the padded `pk_seed`, whose state a
  verifier computes once, so it is not counted. The message is the 32-byte
  signature hash and the context is empty.

  The counts are stated by formula and pinned to the figures of the
  specification, so a change of parameters shows up as a build failure.

  Checked claims:
  * `statefulCompressions_min`, `statefulCompressions_max`: 255 at depth 1
    and 509 at depth 255.
  * `statelessCompressions_eq`: at most 2,792.
  * `wotsTwSteps_le`: no 128-bit digest makes a WOTS-TW verification take
    more than 510 chain steps.
-/

namespace BtcLean.Script.Pq.Cost

open BtcLean.Shrincs

/-- The compressions of SHA-256 on `n` bytes: the padding adds one byte and
the 8-byte length. -/
def sha256Blocks (n : Nat) : Nat := (n + 9 + 63) / 64

/-- The chain steps a WOTS-TW verifier takes for a digest whose 32 digits sum
to `digitSum`: each chain is walked from its digit to 15, the message chains
and then the three digits of the checksum. -/
def wotsTwSteps (digitSum : Nat) : Nat :=
  let checksum := wotsTwChecksumMax - digitSum
  (wotsTwChecksumMax - digitSum) +
    (3 * 15 - (checksum / 256 + checksum / 16 % 16 + checksum % 16))

/-- The most WOTS-TW chain steps is 510, at the all-zero digest. -/
theorem wotsTwSteps_le : ∀ digitSum ≤ 480, wotsTwSteps digitSum ≤ 510 := by decide +kernel

/-- The bound is attained. -/
theorem wotsTwSteps_zero : wotsTwSteps 0 = 510 := by decide

/-- The compressions of hashing the message: an inner hash of the
randomizer, seed, root, two context bytes, the other root and the 32-byte
message, then an outer hash. -/
def messageCompressions : Nat := sha256Blocks (16 + 16 + 16 + 2 + 16 + 32) + sha256Blocks 64

/-- The most compressions a stateless verification takes: the message, the
FORS trees and their roots, and in each hypertree layer the chains, their
compression and the authentication path. -/
def statelessCompressions : Nat :=
  messageCompressions
    + (sphxForsCount + sphxForsCount * sphxForsHeight + sha256Blocks (22 + 16 * sphxForsCount))
    + sphxLayerCount * (wotsTwSteps 0 + sha256Blocks (22 + wotsTwChainsSize) + sphxXmssHeight)

/-- The compressions a stateful verification takes at a leaf depth: the
message, the grinding hash, the chains, whose steps sum to a constant, their
compression and the authentication path. -/
def statefulCompressions (depth : Nat) : Nat :=
  messageCompressions + 1 + (15 * wotsCChainCount - wotsCConstantSum)
    + sha256Blocks (22 + wotsCChainsSize) + depth

theorem statelessCompressions_eq : statelessCompressions = 2792 := by decide
theorem statefulCompressions_min : statefulCompressions 1 = 255 := by decide
theorem statefulCompressions_max : statefulCompressions 255 = 509 := by decide

/-- The bytes of a stateful signature at a leaf depth, up to depth 64 where
the leaf index takes all of its 8 bytes. -/
def statefulSize (depth : Nat) : Nat :=
  1 + 16 + ceilDiv (min depth fxmssIndexBits) 8 + 2 + wotsCChainsSize + 16 * depth

theorem statefulSize_min : statefulSize 1 = shrincsSfSignatureSizeMin := by decide
theorem statefulSize_max : statefulSize 255 = shrincsSfSignatureSizeMax := by decide

end BtcLean.Script.Pq.Cost
