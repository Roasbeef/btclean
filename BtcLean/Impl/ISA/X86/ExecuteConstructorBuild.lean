import BtcLean.Impl.ISA.X86.ExecuteConstructorFields

/-!
  # The checked x86-64 constructor branches

  Checked claims:
  * The error pair and local record pointer survive both actual
    clears. Only success reaches the final publication site.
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


/-- Both branches arrive at their respective epilogues, sharing the
same local copies and clearing the same complete output. -/
theorem buildObject
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase + 143) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 696) (write : UserSpan p.writable sp 696)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    let ok := decide (s.regs 0 = 0)
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64NewBaseSigVerifierBase + (if ok then 494 else 352) ∧
      t.mem = constructorResult s.mem sp ok ∧ t.regs 4 = sp ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 := by
  intro ok
  obtain ⟨u, start, branch, mem, rsp, bp, g, fs, l, h, tag, data, src⟩ :=
    selectedResult code ex pc top (by simpa using read.field 0 392 (by decide))
      (by simpa using write.field 0 392 (by decide))
  have atClear :
      u.pc = btcdAMD64NewBaseSigVerifierBase + (if ok then 361 else 303) := by
    simpa only [ok, decide_eq_true_eq] using branch
  obtain ⟨v, zero, point, heap, tls, regs⟩ :=
    zeroOutput ok (Eval.preserve start code ex) ex atClear rsp (write.field 408 288 (by decide))
      (l.trans lo) (h.trans hi)
  have path := start.trans zero
  rw [mem] at heap
  obtain ⟨stack, _, thread, low, high, ptr, ax, bx⟩ := regs
  cases test : ok
  · rw [test] at point
    exact ⟨v, path, point, heap, stack.trans rsp, thread.trans g, tls.trans fs,
      low.trans (l.trans lo), high.trans (h.trans hi), ax.trans tag, bx.trans data⟩
  rw [test] at point
  obtain ⟨t, copy, done, filled, seg, kept⟩ :=
    publishRecord (Eval.preserve path code ex) ex point (stack.trans rsp)
      (ptr.trans src) read write
  rw [heap] at filled
  obtain ⟨sp', _, g', lo', hi', _, ax', bx'⟩ := kept
  exact ⟨t, path.trans copy, done, filled, sp'.trans (stack.trans rsp),
    g'.trans (thread.trans g), seg.trans (tls.trans fs), lo'.trans (low.trans (l.trans lo)),
    hi'.trans (high.trans (h.trans hi)), ax'.trans (ax.trans tag), bx'.trans (bx.trans data)⟩

end BtcLean.Impl.ISA.X86.Execute
