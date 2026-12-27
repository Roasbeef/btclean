import BtcLean.Impl.ISA.X86.Decode
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The atomic addition to a counter as a call on x86-64

  Go adds one to the counter of the readers of a lock, and later takes one
  from it, with `lock xadd %edx, 16(%rax)`. The machine of these proofs runs
  one goroutine, and its decoder does not cover the prefix LOCK. A run stops
  at such an instruction like at a call. This module gives the bytes of the
  instruction and says when the program may execute it.

  Checked claims:
  * The decoder does not cover the instruction.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The bytes of `lock xadd %edx, 16(%rax)`. -/
def counterAdd : Array (BitVec 8) := #[0xf0, 0x0f, 0xc1, 0x50, 0x10]

/-- Execution is at the atomic addition of EDX to the word of 32 bits at the
offset 16 of the object in RAX, which the program may read and write. -/
structure AtomicCall (p : Permissions) (s : State) : Prop where
  /-- The instruction is in memory. -/
  code : Mapped s.pc counterAdd s.mem
  /-- It is executable. -/
  text : UserSpan p.executable s.pc 5
  /-- The counter can be read. -/
  read : UserSpan p.readable (s.regs 0 + 16) 4
  /-- The counter can be written. -/
  write : UserSpan p.writable (s.regs 0 + 16) 4

/-- The decoder does not cover the instruction, so no checked step leaves it. -/
theorem counterAdd_none : decodeExact counterAdd.toList = none := by decide +kernel

end BtcLean.Impl.ISA.X86
