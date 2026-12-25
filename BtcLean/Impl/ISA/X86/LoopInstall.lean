import BtcLean.Impl.ISA.LoopBetween
import BtcLean.Impl.ISA.LoopReady
import BtcLean.Impl.ISA.X86.LoopNextCode

/-!
  # The tokenizer of the next script in Step on x86-64

  Checked claims:
  * Step stores a new tokenizer record for the script in the registers. The
    other known fields of the engine keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop (TokenAt owned_part)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash.Tail (area_apart cleared scratch_changes)

set_option maxRecDepth 65536

variable {p : Permissions} {H : GoHeap} {sp g vm back data : Word} {o : Nat → Word}
  {depth len room : Nat} {I : Word → Prop} {start first m heap : Memory} {s : State} {E : Fields}

/-- The other fields survive a change of the tokenizer. -/
theorem Board.spared {A : StackArea} (h : Board p H A I m vm E)
    (e : GoEffect p writerAssert H A.sp [(vm + word 176, 88)] 0 m heap)
    (away : ∀ q ∈ E, q.1 + q.2.1 ≤ 176 ∨ 264 ≤ q.1) : Board p H A I heap vm E where
  source := h.source.grown e.grown
  write_ := h.write_
  own r mem := (h.own r mem).after e.grown
  fields q mem := (e.read (h.source.2.1.field q.1 q.2.1 (h.inside q mem)) (.single
    (fields_apart (by have := away q mem; omega) ⟨h.inside q mem, by decide⟩))).trans
      (h.fields q mem)
  inside := h.inside

/-- Step stores the tokenizer record of the selected script. -/
theorem Stepping.installs (b : Turning p H sp g depth I start first vm back o s.mem)
    (e : Board p H ⟨sp, depth, turnLayout.top⟩ I s.mem vm E)
    (away : ∀ q ∈ E, q.1 + q.2.1 ≤ 176 ∨ 264 ≤ q.1)
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (tables : Opcodes p I start) (deep : 128 ≤ depth)
    (run : Runs (btcdAMD64EngineStepBase + word 1478) sp g s)
    (zeros : s.regs 2 = 0 ∧ s.regs 0 = 0 ∧ s.regs 1 = 0)
    (slice : s.regs 8 = data ∧ s.regs 9 = word len ∧ s.regs 6 = word room) :
    CheckedArrives p s fun u => Runs (btcdAMD64EngineStepBase + word 1765) sp g u ∧
      Turning p H sp g depth I start first vm back o u.mem ∧
      Board p H ⟨sp, depth, turnLayout.top⟩ I u.mem vm E ∧
      TokenAt vm data len room 0 u.mem ∧ readLE u.mem (vm + 208) 4 = 0xffffffff := by
  have ex := code.1
  have k := b.kept
  have f := k.frame
  have text := code.now f
  dsimp only at text ex
  have base : sp - word 128 + 128 = sp := by simp only [word]; bv_omega
  have low := f.callee (k := 128) (d := depth - 128) (top := 440) (by dsimp only; omega)
    (by dsimp only [Layout.top]; omega) (by decide)
  have write := user.write (low.held.base low.held.write)
  have read := user.read (low.held.base low.held.read)
  dsimp only [StackArea.callee] at write read
  have safe : DisjointRead (sp - word 128) 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size :=
    area_apart (a := ⟨sp, depth, turnLayout.top⟩)
      ⟨code.2.1.1, fun i hi => f.off _ (code.2.1.2 i hi)⟩ deep (by dsimp only [Layout.top]; omega)
  have off : DisjointRead (sp - word 128) 440 vm 440 :=
    area_apart (a := ⟨sp, depth, turnLayout.top⟩) e.source.2.2 deep
      (by dsimp only [Layout.top]; omega)
  have own := owned_part (e.own (vm + word 176, 112) (by simp)) (off := 0) (k := 88)
    (show 0 + 88 ≤ 112 by decide)
  rw [show vm + word 176 + word 0 = vm + word 176 from BitVec.add_zero _] at own
  have outside : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size := by
    intro i lt
    by_contra! inside
    have bad := e.write_.2 _ inside
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact p.protectedCode _ (ex.2 i lt).2 bad
  have flag := user.read (tables.barrier.mono fun _ h => h.1)
  obtain ⟨pc, r, fl, m, fs⟩ := s
  obtain ⟨rfl, stack, thread, lo, hi⟩ := run
  dsimp only at stack thread lo hi zeros slice b e k f text own
  have top := stack.trans base.symm
  refine arrives_bind (Execute.clearTemp text ex safe write top lo hi) fun t1 ⟨pc1, regs1, fs1,
    mem1⟩ => ?_
  obtain ⟨_, r1, f1, m1, _⟩ := t1
  dsimp only at pc1 regs1 fs1 mem1
  subst pc1 regs1 fs1 mem1
  have near : DisjointRead (sp - word 128) 320 btcdAMD64EngineStepBase btcdAMD64EngineStep.size :=
    fun i hi => le_trans (by decide) (safe i hi)
  have text1 : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep
      (Execute.clearScratch m (sp - word 128)) :=
    (Changes.framed (cleared m (sp - word 128)) (.head [])).mapped (.single near) text
  refine arrives_bind (Execute.initTemp text1 ex safe write (by simpa [put] using top)
    (by simpa [put] using zeros.1) (by simpa [put] using zeros.2.1)
    (by simpa [put] using zeros.2.2)) fun t2 ⟨pc2, regs2, fs2, mem2⟩ => ?_
  obtain ⟨_, _, f2, m2, _⟩ := t2
  dsimp only at pc2 regs2 fs2 mem2
  subst pc2 regs2 fs2
  have mem2 : m2 = Execute.initScratch (Execute.clearScratch m (sp - word 128)) (sp - word 128)
      data (word len) (word room) := by simpa [put, slice.1, slice.2.1, slice.2.2] using mem2
  have writes := mem2 ▸ Execute.scratch_framed m (sp - word 128) data (word len) (word room)
  have k2 := k.wrote (rs := [(0, 192)]) (scratch_changes writes) deep (fun w mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (.refl _)
    exact .inr ⟨_, .head _, .refl _⟩) (of_decide_eq_true rfl) (by decide)
  have b2 := b.turn k2
  have e2 := e.kept k2
  have dest : readLE m2 (sp - word 128 + 360) 8 = vm + 176 := by
    have at_ : sp - word 128 + 360 = sp + 232 := by simp only [word]; bv_omega
    rw [at_]
    exact known% k2 232 8 (vm + 176)
  refine arrives_bind (Execute.copyTemp (code.now k2.frame) ex outside
    (user.write e.write_) read off flag (tables.now k2.frame).2 (by simpa [put] using top)
    rfl dest) fun u ⟨pc3, stack3, thread3, fs3, lo3, hi3, mem3⟩ => ?_
  have writes3 : Changes [(vm + word 176, 88)] m2 u.mem :=
    .framed (mem3 ▸ Execute.lockCopy_framed m2 (sp - word 128) vm) (.head _)
  have fresh : Scan.Fresh u.mem (vm + 176) data (word len) (word room) := by
    rw [mem3, mem2]
    exact Execute.fresh_lockCopy ..
  have effect : GoEffect p writerAssert H sp [(vm + word 176, 88)] 0 m2 u.mem :=
    (own.after k2.effect.grown).own (.head _) writes3
  have b3 := b2.change (qs := [(vm + word 176, 112)]) (n := 0) (effect.mono fun q mem => ?_)
    (fun q mem => by rw [List.mem_singleton.mp mem]; simp)
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact e2.own _ (by simp))
    (of_decide_eq_true rfl) (Nat.zero_le _)
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fresh
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at f1 f2 f3 f4 f5 f6 f7
    exact ⟨by rw [pc3]; decide, u, .refl, ⟨pc3, stack3.trans base, thread3.trans thread,
      lo3.trans lo, hi3.trans hi⟩, b3, e2.spared effect away, ⟨f1, f2, f3, f4, f6⟩,
      (Next.readFour _ _).symm.trans (congrArg (BitVec.zeroExtend 64) f5)⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; decide⟩

end BtcLean.Impl.ISA.X86.Loop
