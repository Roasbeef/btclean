import BtcLean.Impl.ISA.Core.ShaWords
import BtcLean.Impl.ISA.Reflect.Assignment
import BtcLean.Impl.ISA.RV64.CoreSha256.TransformCall
import BtcLean.Impl.ISA.Core.ShaChaining

/-!
  # The stages of the SHA-256 block function

  A stage gives the base addresses for one block and the chaining words before
  or after it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining progress)

/-- The words of the message of a call. -/
def messageWords (u : State) : Array UInt32 :=
  Sha256.toWords (ShaReply.argument u.mem (u.regs 11) (64 * u.regs 12)).toArray

/-- The chaining words after some blocks of a call. -/
def stateAfter (u : State) (blocks : Nat) : Array UInt32 :=
  progress (chaining u.mem (u.regs 10)) (messageWords u) blocks

/-- The addresses for block `i` of a call and the chaining words after `done` blocks. -/
structure Stage (u : State) (cell guard : Word) (i done : Nat) (A : Assignment) : Prop where
  /-- The lowest address of the frame. -/
  low : A.base 1 = u.regs 2 - 640
  /-- The address of the chaining words. -/
  state : A.base 2 = u.regs 10
  /-- The address of the block. -/
  chunk : A.base 3 = u.regs 11 + BitVec.ofNat 64 (64 * i)
  /-- The number of the remaining blocks. -/
  left : A.base 4 = u.regs 12 - BitVec.ofNat 64 i
  /-- The address of the stack guard. -/
  cell : A.base 5 = cell
  /-- The stack guard. -/
  guard : A.base 6 = guard
  /-- The registers of the caller. -/
  kept : ∀ j < 32, A.base (100 + j) = u.regs j
  /-- The chaining words. -/
  words : ∀ k < 8, A.free (1 + k) = (stateAfter u done)[k]!.toBitVec

end BtcLean.Impl.ISA.RV64.CoreSha256
