import BtcLean.Impl.ISA.X86.ExecuteConstructorPointers

/-!
  # The two local x86-64 verifier copies

  Checked claims:
  * The parser's fourteen words pass through the upper record
    to the lower record before the caller tests its error register.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


/-- The two adjacent local records receive copies of the parser's result. -/
def localCopies (m : Memory) (sp : Word) : Memory :=
  copyFields (copyFields m sp (sp + 280) 14) (sp + 280) (sp + 168) 14

/-- Both local copies precede the branch. The original error words
and the pointer to the second record remain live. -/
theorem copyLocals
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase + 143) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 392) (write : UserSpan p.writable sp 392) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64NewBaseSigVerifierBase + 298 ∧
      t.mem = localCopies s.mem sp ∧ t.regs 4 = sp ∧ t.regs 5 = s.regs 5 ∧
      t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧
      t.regs 47 = s.regs 47 ∧ t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 ∧
      t.regs 11 = sp + 168 := by
  obtain ⟨_, a, first, next, begin, rsp, bp, g, seg, lo, hi, tag, arg, src, dst⟩ :=
    pointUpper (f := s.flags) (fs := s.fsBase) code ex top
  rw [← pc] at first
  have incoming : UserSpan p.readable sp 112 := by simpa using read.field 0 112 (by decide)
  have away : DisjointRead (sp + 280) 112 sp 112 := by
    simpa using (show DisjointRead (sp + 280) 112 (sp + 0) 112 from .atOffsets sp (by decide))
  obtain ⟨_, b, upper, stop, mem, rsp', bp', g', seg', lo', hi', tag', arg', ptr, _⟩ :=
    (copySites (r := a.regs) (f := a.flags) (fs := a.fsBase) (begin.symm ▸ code)
      ex away incoming (write.field 280 112 (by decide))).1 src dst
  rw [← next] at upper
  have path : CheckedTrace p s b := first.trans upper
  obtain ⟨_, c, lower, atCopy, heap, stack, frame, tls, base, l, h, ax, bx, fromPtr, toPtr⟩ :=
    pointLower (f := b.flags) (fs := b.fsBase) (Eval.preserve path code ex) ex (rsp'.trans rsp)
  rw [← stop] at lower
  have run := path.trans lower
  obtain ⟨_, t, last, done, out, stack', frame', tls', base', l', h', ax', bx', _, addr⟩ :=
    (copySites (r := c.regs) (f := c.flags) (fs := c.fsBase) (Eval.preserve run code ex)
      ex (.atOffsets sp (by decide)) (read.field 280 112 (by decide))
      (write.field 168 112 (by decide))).2.1 (fromPtr.trans (ptr.trans dst)) toPtr
  rw [← atCopy] at last
  refine ⟨t, run.trans last, done, ?_, stack'.trans stack,
    frame'.trans (frame.trans (bp'.trans bp)), tls'.trans (tls.trans (g'.trans g)),
    base'.trans (base.trans (seg'.trans seg)), l'.trans (l.trans (lo'.trans lo)),
    h'.trans (h.trans (hi'.trans hi)), ax'.trans (ax.trans (tag'.trans tag)),
    bx'.trans (bx.trans (arg'.trans arg)), addr.trans toPtr⟩
  rw [out, heap, mem, begin]
  rfl

end BtcLean.Impl.ISA.X86.Execute
