import BtcLean.Impl.ISA.Core.ShaChaining
import BtcLean.Impl.ISA.Core.ShaWords
import BtcLean.Impl.ISA.Reflect.Assignment
import BtcLean.Impl.ISA.X86.CoreSha256.TransformCall

/-!
  # The stages of the SHA-256 block function on x86-64

  A stage gives the base addresses for one block and the chaining words before
  or after it.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining progress)

/-- The words of the message of a call. -/
def messageWords (u : State) : Array UInt32 :=
  Sha256.toWords (ShaReply.argument u.mem (u.regs 6) (64 * u.regs 2)).toArray

/-- The chaining words after some blocks of a call. -/
def stateAfter (u : State) (blocks : Nat) : Array UInt32 :=
  progress (chaining u.mem (u.regs 7)) (messageWords u) blocks

/-- The addresses for block `i` of a call and the chaining words after `done` blocks. -/
structure Stage (u : State) (i done : Nat) (A : Assignment) : Prop where
  /-- The FS segment. -/
  segment : A.base 1 = u.fsBase
  /-- The lowest address of the frame. -/
  low : A.base 2 = u.regs 4 - 200
  /-- The address of the chaining words. -/
  state : A.base 3 = u.regs 7
  /-- The address of the block. -/
  chunk : A.base 4 = u.regs 6 + BitVec.ofNat 64 (64 * i)
  /-- The number of the remaining blocks. -/
  left : A.base 5 = u.regs 2 - BitVec.ofNat 64 i
  /-- The stack guard. -/
  guard : A.base 6 = readLE u.mem (u.fsBase + 0x28) 8
  /-- The return address. -/
  link : A.base 7 = readLE u.mem (u.regs 4) 8
  /-- The registers of the caller. -/
  kept : ∀ j < 49, A.base (100 + j) = u.regs j
  /-- The chaining words. -/
  words : ∀ k < 8, A.free (1 + k) = (stateAfter u done)[k]!.toBitVec

end BtcLean.Impl.ISA.X86.CoreSha256
