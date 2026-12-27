import BtcLean.Impl.ISA.LoopPoised
import BtcLean.Impl.ISA.X86.LoopBlock
import BtcLean.Impl.ISA.X86.LoopSpilled

/-!
  # The state at the block of an opcode on x86-64

  The dispatcher of btcd jumps to one block of code for each opcode. The blocks
  start in the same state, also if the stack has more items than the limit.

  Checked claims:
  * A block may call a function and may read the first byte of the engine.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The state at the block of an opcode for any number of items. The variables of `v` are those of
the dispatcher. -/
structure AtSpot (j : Job) (v : Visit) (off : Nat) (s : State) : Prop where
  /-- Execution is at the block, in the frame of the dispatcher. -/
  run : Runs (btcdAMD64DispatchOpcodeBase + word off) (v.a.sp - word 104) v.g s
  /-- The permitted addresses are user addresses. -/
  user : Canonical j.p
  /-- The arguments of the dispatcher. -/
  args : dispatchArgs j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data s.regs
  /-- The opcode. -/
  byte : s.regs 2 = wide v.op
  /-- The arguments on the stack. -/
  spilled : Spilled j.pl.vm v.data (v.a.sp - word 104) s.mem
  /-- The memory. -/
  poised : Poised (j.under 104) v s.mem

variable {j : Job} {v : Visit} {off : Nat} {s : State}

/-- The return address of a call fits below the frame of the dispatcher. -/
theorem AtSpot.link (h : AtSpot (j.under 8) v off s) :
    UserSpan j.p.writable (v.a.sp - word 104 - 8) 8 := by
  have deep : j.need + 112 ≤ v.a.depth := h.poised.area.1
  have held := h.poised.frame.held
  have low := h.user.write (held.low (k := 112) (n := 8) held.write (by omega) (by omega))
  rwa [show v.a.sp - word 104 - 8 = v.a.sp - word 112 from BitVec.sub_sub _ _ _]

/-- The block may read the first byte of the engine. -/
theorem AtSpot.engine (h : AtSpot j v off s) : UserSpan j.p.readable (s.regs 0) 1 := by
  have := h.poised.holds.engine.read.field 0 1 (by decide)
  rw [BitVec.add_zero] at this
  rw [h.args.1]
  exact h.user.read this

end BtcLean.Impl.ISA.X86.Loop
