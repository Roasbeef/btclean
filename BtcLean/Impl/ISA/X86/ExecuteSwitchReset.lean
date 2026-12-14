import BtcLean.Impl.ISA.X86.ExecuteSwitchFresh

/-!
  # Resetting the x86-64 engine for the second script

  Checked claims:
  * The index, both counters and the code separator reset before copying.
  * The linked Step selects a nonempty locking script after the alternate
    stack drop and prepares the temporary tokenizer.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp vm pair fs data len cap : Word} {s t u : State}


open RV64.Execute (Plain resetCounters)

variable {bp ra g : Word} {bytes : List UInt8}

/-- At script index one both counters and the code separator have been reset. -/
def lockIndex (m : Memory) (vm : Word) : Memory :=
  storeLE 8 (nextIndex m vm) (vm + 168) 0

/-- Each reset is a write within the engine. -/
theorem lockIndex_framed (m : Memory) (vm : Word) :
    Framed m (lockIndex m vm) vm 440 := by
  unfold lockIndex nextIndex resetCounters
  iterate 4 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The exact temporary image before reading the write barrier. -/
def lockTemp (m : Memory) (sp vm data len cap : Word) : Memory :=
  initScratch (clearScratch (lockIndex m vm) sp) sp data len cap

private theorem selected (apart : DisjointRead vm 440 pair 48)
    (src : SliceAt m (pair + 24) data len cap) :
    SliceAt (nextIndex m vm) (pair + 24) data len cap := by
  have frame : Framed m (nextIndex m vm) vm 440 := by
    unfold nextIndex resetCounters
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  have same (off : Word) (fit : off.toNat + 8 ≤ 48) :=
    frame (pair + off) 8 (by simpa using apart.field off.toNat 8 fit)
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, same]
  simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] using src

/-- The original header array supplies the slice at the temporary setup. -/
theorem prepareLock (access : StepAccess p sp vm g data bytes)
    (write : UserSpan p.writable vm 440)
    (array : UserSpan p.readable pair 48) (apart : DisjointRead vm 440 pair 48)
    (method : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (saved : SavedCalls m sp vm bp ra) (plain : Plain m vm 0)
    (headers : readLE m (vm + 128) 8 = pair) (slice : SliceAt m (pair + 24) data len cap)
    (nonempty : len ≠ 0) (version : readLE m (vm + 80) 2 = 0)
    (top : r 4 = sp + 128) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 453, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1562 ∧ t.regs 4 = sp + 128 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 7 = sp + 232 ∧ t.mem = lockTemp m sp vm data len cap) := by
  have safe := missesText write access.step
  obtain ⟨initial, ⟨pc, a, fl, mem, tls⟩, run, addr, stack, thread, seg, l, h, ptr, same⟩ :=
    advanceScript (f := f) (fs := fs) method access.step safe access.read access.engine write top
      saved.2.2.2.2.2.2.2 plain
  dsimp only at addr stack thread seg l h ptr same
  subst pc mem tls
  have frame : Framed m (nextIndex m vm) vm 440 := by
    unfold nextIndex resetCounters
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  obtain ⟨_, ⟨pc, b, f', mem, tls⟩, route, addr, rsp, reg, seg, low, high, zero, left, right,
      base, size, capacity, same⟩ :=
    selectLock (f := fl) (fs := fs) (frame.mapped safe method) access.step safe access.engine
      write array apart ptr (Scan.read_eight ..)
      (by simp (disch := decide) only [nextIndex, resetCounters, DisjointRead.read_field, headers])
      (by simp (disch := decide) only
        [nextIndex, resetCounters, DisjointRead.read_field, plain.2.1])
      (selected apart slice) nonempty
      (by simp (disch := decide) only [nextIndex, resetCounters, DisjointRead.read_field, version])
  dsimp only at addr rsp reg seg low high zero left right base size capacity same
  subst pc mem tls
  have image := (lockIndex_framed m vm).mapped safe method
  have stack' := rsp.trans stack
  obtain ⟨_, ⟨pc, c, f'', mem, tls⟩, cleared, addr, state, seg, same⟩ :=
    clearTemp (f := f') (fs := fs) image access.step access.stepApart access.write stack'
      (low.trans (l.trans lo)) (high.trans (h.trans hi))
  dsimp only at addr state seg same
  subst pc c mem tls
  have scratch : Framed (lockIndex m vm) (clearScratch (lockIndex m vm) sp) sp 440 := by
    simp only [clearScratch, List.foldl_cons, List.foldl_nil]
    iterate 11 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  obtain ⟨_, v, fill, dest, regs, segment, out⟩ :=
    initTemp (f := f'') (fs := fs) (r := put b 7 (sp + 232))
      (scratch.mapped access.stepApart image) access.step access.stepApart access.write stack'
      zero left right
  refine ⟨initial, v, ((run.trans route).trans cleared).trans fill, dest, ?_⟩
  rw [regs, out, ← base, ← size, ← capacity]
  exact ⟨stack', reg.trans thread, segment, low.trans (l.trans lo), high.trans (h.trans hi), rfl,
    rfl⟩

end BtcLean.Impl.ISA.X86.Execute
