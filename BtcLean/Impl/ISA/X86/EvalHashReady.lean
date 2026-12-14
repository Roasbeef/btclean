import BtcLean.Impl.ISA.X86.EvalHashResult

/-!
  # The first x86-64 SHA context

  Each block uses the bytes of the original mapped interpreter.
  The allocation may initially contain any values. At the branch
  destination all of its bytes and the register value for the
  impending context clear are zero.

  Checked claims:
  * After the allocator reply the checked path prepares to clear
    the SHA context and preserves the earlier key slot pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {buf : Word}

/-- The checked state immediately before the SHA context clear. -/
structure Ready (p : Permissions) (base sp buf : Word) (s t : State) : Prop where
  /-- The handler continues from the reached allocator response. -/
  path : CheckedTrace p s t
  /-- The REP STOSQ encoding starts here. -/
  pc : t.pc = base + 9537
  /-- The thread base survives. -/
  tls : t.fsBase = s.fsBase
  /-- The stack pointer is unchanged. -/
  top : t.regs 4 = s.regs 4
  /-- RBP still addresses the interpreter frame. -/
  frame : t.regs 5 = sp + 1840
  /-- R13 still addresses the occupied top slot. -/
  slot : t.regs 13 = s.regs 13
  /-- The locking script object survives. -/
  script : t.regs 12 = s.regs 12
  /-- The blocks preserve the register word following the SIMD slots. -/
  extra : t.regs 48 = s.regs 48
  /-- The clear starts at the SHA context. -/
  dst : t.regs 7 = sp + 1488
  /-- RCX counts words. -/
  count : t.regs 1 = 13
  /-- RAX holds the value to store. -/
  value : t.regs 0 = 0
  /-- The buffer and its header account for all changes. -/
  state : t.mem = published s.mem sp buf
  /-- The header describes the complete result storage. -/
  result : Output.Header t.mem (sp + 960#64) buf (buf + 20) (buf + 20)
  /-- Every byte in the initialized storage is zero. -/
  bytes : ∀ i : Nat, i < 20 → t.mem (buf + word i) = 0

/-- With an aligned 20-byte allocation, the fourth opcode test
reaches the SHA clear with its precise count and address. -/
theorem prepare (image : Mapped base coreAMD64EvalScript s.mem)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (pc : s.pc = base + 2675) (bp : s.regs 5 = sp + 1840)
    (ptr : s.regs 0 = buf) (len : s.regs 3 = 20) (size : s.regs 14 = 20)
    (op : readLE s.mem (sp + 180#64) 4 = 169)
    (round : (buf + 9) &&& -8 = buf + 8)
    (space : UserSpan p.writable buf 20) (gap : DisjointRead buf 20 sp 1848) :
    ∃ t, Ready p base sp buf s t := by
  have first := region_mapped image 2675 93
  have hot := region_span exec (by decide +kernel : 2675 + 93 ≤ coreAMD64EvalScript.size)
  rw [← fillCode_eq] at first hot
  have start : (⟨base + 2675#64 + 0, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s := by
    rw [addZero, ← show s.pc = base + 2675#64 from pc]
  have init := fill (f := s.flags) (fs := s.fsBase) first bp ptr len size round access write
    (by rw [BitVec.add_assoc]; exact (exec.2 2768 (by decide +kernel)).1) space hot
  rw [start] at init
  obtain ⟨_, u, path, next, tls, rsp, rbp, slot, script, extra, endPtr, saved, state⟩ := init
  have current := preserve path image exec
  have mapped := region_mapped current 2768 64
  have testsEx := region_span exec (by decide +kernel : 2768 + 64 ≤ coreAMD64EvalScript.size)
  have arm := region_mapped current 9523 14
  have shaEx := region_span exec (by decide +kernel : 9523 + 14 ≤ coreAMD64EvalScript.size)
  have branch : base + 9523#64 = base + 2768#64 + 6755 := by rw [BitVec.add_assoc]; rfl
  rw [← publish_eq.1] at mapped testsEx
  rw [← publish_eq.2, branch] at arm shaEx
  have atTest : (⟨base + 2768#64 + 0, u.regs, u.flags, u.mem, u.fsBase⟩ : State) = u := by
    rw [BitVec.add_assoc] at next
    rw [addZero, ← show u.pc = base + 2768#64 from next]
  have finish := publish (f := u.flags) (fs := u.fsBase) mapped arm (rbp.trans bp) endPtr
    (by rw [state]; exact saved.trans (reload s.mem gap))
    (by rw [state, savedOp s.mem gap, op]) access write testsEx shaEx
    (by rw [BitVec.add_assoc]; exact (exec.2 9537 (by decide +kernel)).1)
  rw [atTest] at finish
  obtain ⟨_, t, run, dest, thread, stack, frame, last, obj, keep, target, count, value, out⟩ :=
    finish
  rw [state] at out
  rw [BitVec.add_assoc] at dest
  exact ⟨t, path.trans run, dest, thread.trans tls, stack.trans rsp, frame.trans (rbp.trans bp),
    last.trans slot, obj.trans script, keep.trans extra, target, count, value, out,
    by rw [out]; exact header _ gap, by rw [out]; exact zero _ gap⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
