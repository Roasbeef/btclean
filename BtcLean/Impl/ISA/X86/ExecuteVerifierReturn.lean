import BtcLean.Impl.ISA.X86.ExecuteVerifierOutput

/-!
  # Both linked parseBaseSigVerifier returns on x86-64

  Checked claims:
  * The caller's frame and link survive every store. The parser
    restores RBP and returns the original error interface or nil.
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


/-- From the selected branch the enclosing parser reaches its checked
RET. The returned interface, stack, frame and memory use the same run. -/
theorem parseBaseResult (ok : Bool)
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64ParseBaseSigVerifierBase + (if ok then 252 else 423))
    (top : s.regs 4 = sp + 8) (write : UserSpan p.writable sp 192)
    (read : UserSpan p.readable sp 248)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (ret : readLE s.mem (sp + 72) 8 = btcdAMD64NewBaseSigVerifierBase + 143) :
    ∃ t, Returns p s (· = t) ∧ t.pc = btcdAMD64NewBaseSigVerifierBase + 143 ∧
      t.regs 4 = sp + 80 ∧ t.regs 5 = readLE s.mem (sp + 64) 8 ∧
      t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.mem = recordResult s.mem sp s.regs ok ∧
      t.regs 0 = (if ok then 0 else s.regs 3) ∧ t.regs 3 = (if ok then 0 else s.regs 1) := by
  obtain ⟨u, run, done, stack, thread, tls, low, high, mem, err⟩ :=
    makeResult ok code ex pc top write read lo hi
  have frame : Framed s.mem u.mem (sp + 80) 112 := by rw [mem]; apply recordFramed
  have link := (frame (sp + 72#64) 8 (.atOffsets sp (by decide))).trans ret
  obtain ⟨before, t, path, fetched, step, next, rsp, bp, g, seg, l, h, same, tag, data⟩ :=
    returnParser (f := u.flags) (fs := u.fsBase) ok (Eval.preserve run code ex) ex read stack link
  rw [← done] at path
  refine ⟨t, Returns.prepend run ⟨before, t, path, fetched, step, rfl⟩, next, rsp,
    bp.trans (frame _ _ (.atOffsets sp (by decide))), g.trans thread, seg.trans tls,
    l.trans low, h.trans high, same.trans mem, ?_⟩
  rw [tag, data]
  cases ok
  · exact err rfl
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
