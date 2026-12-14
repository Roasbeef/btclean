import BtcLean.Impl.ISA.X86.ExecuteConstructorLoop

/-!
  # The checked x86-64 constructor output setup

  Checked claims:
  * Each linked setup computes the same destination and count.
  * Every output byte is cleared before either continuation.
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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

variable {s t : State}

/-- On either branch the caller names the output at +408 and
selects four passes through the same loop body. -/
theorem pointOutput (ok : Bool)
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (top : r 4 = sp) :
    CheckedArrives p
      ⟨btcdAMD64NewBaseSigVerifierBase + (if ok then 361 else 303), r, f, m, fs⟩ (fun t =>
        t.pc = btcdAMD64NewBaseSigVerifierBase + (if ok then 374 else 316) ∧
        t.mem = m ∧ t.fsBase = fs ∧ ResultRegs r t.regs ∧
        t.regs 1 = sp + 408 ∧ t.regs 2 = 4) := by
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · x86_block mapped 316
    simp only [top, zeroAdd]
    exact ⟨(ex.2 316 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  x86_block mapped 374
  simp only [top, zeroAdd]
  exact ⟨(ex.2 374 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The checked branch-specific setup, loop and tail clear the
full result without disturbing the error interface. -/
theorem zeroOutput (ok : Bool)
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase + (if ok then 361 else 303))
    (top : s.regs 4 = sp) (write : UserSpan p.writable (sp + 408) 288)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64NewBaseSigVerifierBase + (if ok then 410 else 352) ∧
      t.mem = blankObject s.mem (sp + 408) 36 ∧ t.fsBase = s.fsBase ∧
      ResultRegs s.regs t.regs := by
  obtain ⟨_, u, run, point, mem, seg, regs, ptr, len⟩ :=
    pointOutput (f := s.flags) (fs := s.fsBase) ok mapped ex top
  rw [← pc] at run
  let site := btcdAMD64NewBaseSigVerifierBase + (if ok then 374 else 316)
  have parts : Mapped site resultCodeBytes u.mem ∧
      UserSpan p.executable site resultCodeBytes.size ∧ (site + 36).toNat < 2 ^ 47 := by
    rw [mem]
    unfold site
    cases ok
    · rw [resultCodeBytes_eq.1]
      exact ⟨region_mapped mapped _ _, ex.field 316 36 (by decide +kernel), by decide⟩
    rw [resultCodeBytes_eq.2]
    exact ⟨region_mapped mapped _ _, ex.field 374 36 (by decide +kernel), by decide⟩
  obtain ⟨t, step, atRet, preserve, tls, heap⟩ := zeroResultLoop
    parts.1 parts.2.1 parts.2.2 write point ptr len
    (regs.2.2.2.1.trans lo) (regs.2.2.2.2.1.trans hi)
  refine ⟨t, run.trans step, ?_, ?_, tls.trans seg, regs.trans preserve⟩
  · rw [atRet]
    cases ok <;> rfl
  rw [heap, mem]

end BtcLean.Impl.ISA.X86.Execute
