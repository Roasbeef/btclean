import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.Core.ShaWords
import BtcLean.Impl.ISA.Symbolic.Regions

/-!
  # The arguments of btcd's SHA-256 block function

  Checked claims:

  * each block is a part of the message
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha (chaining progress slice)

/-- The addresses of a call of the block function. -/
structure Places where
  /-- The stack pointer after the entry. -/
  low : Word
  /-- The chaining words. -/
  state : Word
  /-- The first block. -/
  chunk : Word
  /-- The goroutine. -/
  routine : Word
  /-- The number of blocks. -/
  count : Nat

namespace Places

/-- The bytes of the message. -/
abbrev message (P : Places) : Word × Nat := (P.chunk, 64 * P.count)

/-- The slots for the message schedule. -/
abbrev frame (P : Places) : Word × Nat := (P.low + 8#64, 64)

/-- The words of the message. -/
def words (P : Places) (m : Memory) : Array UInt32 :=
  Sha256.toWords (slice m P.chunk (64 * P.count)).toArray

/-- The chaining words after some blocks. -/
def after (P : Places) (m : Memory) (blocks : Nat) : Array UInt32 :=
  progress (chaining m P.state) (P.words m) blocks

end Places

/-- One block is a part of the message. -/
theorem Places.block_part (P : Places) {i : Nat} (lt : i < P.count) :
    Part (P.chunk + BitVec.ofNat 64 (64 * i), 64) P.message := by
  refine Part.at_ (s := P.message) _ _ ?_
  rw [BitVec.toNat_ofNat]
  have := Nat.mod_le (64 * i) (2 ^ 64)
  dsimp only
  omega

end BtcLean.Impl.ISA.RV64.GoSha256
