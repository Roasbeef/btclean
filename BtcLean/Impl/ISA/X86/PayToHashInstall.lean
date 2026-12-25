import BtcLean.Impl.ISA.X86.ExecuteSwitchCopy
import BtcLean.Impl.ISA.X86.ExecuteSwitchFresh
import BtcLean.Impl.ISA.X86.OneByte
import BtcLean.Impl.ISA.X86.PayToHashStart

/-!
  # The tokenizer of the next script in Step on x86-64

  Checked claims:
  * Step sets the engine's tokenizer to the start of the selected script. The
    other fields of the engine do not change.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm main bp ra data len room : Word}
  {rs : List (Word × Nat)}
  {depth cost i n k : Nat} {I : Word → Prop} {start first m heap : Memory} {s : State} {v : View}
  {a : StackArea}

/-- An object outside the area lies outside each part of it. -/
theorem area_apart {b : Word} (off : Span a.Off b n) (deep : k ≤ a.depth) (fits : i ≤ k + a.top) :
    DisjointRead (a.sp - word k) i b n := by
  intro j lt
  have far := off.2 j lt
  unfold StackArea.Off at far
  have := (b + BitVec.ofNat 64 j - (a.sp - word a.depth)).isLt
  have small : a.depth < 2 ^ 64 := by omega
  simp only [word] at far this ⊢
  have eq : b + BitVec.ofNat 64 j - (a.sp - BitVec.ofNat 64 k) =
      b + BitVec.ofNat 64 j - (a.sp - BitVec.ofNat 64 a.depth) - BitVec.ofNat 64 (a.depth - k) := by
    rw [show BitVec.ofNat 64 (a.depth - k) = BitVec.ofNat 64 a.depth - BitVec.ofNat 64 k by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega]
    bv_omega
  rw [eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat]
  omega

/-- The vector stores of Step write to its frame and to the unused stack. -/
theorem scratch_changes (writes : Scan.Framed m heap (sp - word 128) 320) :
    Changes [(sp - word 128, 128), (sp + word 0, 192)] m heap := by
  intro x gap
  refine Changes.framed (rs := [(sp - word 128, 320)]) writes (.head _) x fun r one => ?_
  obtain rfl := List.mem_singleton.mp one
  have low := gap _ (.head _)
  have high := gap _ (.tail _ (.head _))
  simp only [word] at low high ⊢
  bv_omega

/-- The first stores only clear the scratch part of the frame. -/
theorem cleared (m : Memory) (x : Word) : Scan.Framed m (Execute.clearScratch m x) x 320 := by
  simp only [Execute.clearScratch, List.foldl_cons, List.foldl_nil]
  iterate 11 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The engine with a new tokenizer. -/
theorem _root_.BtcLean.Impl.ISA.X86.PayToHash.Engine.restart
    (e : Engine p H a I m vm main (v.fields main))
    (writes : Changes [(vm + word 176, 88)] m heap)
    (fresh : Scan.Fresh heap (vm + 176) data len room) :
    Engine p H a I heap vm main (({ v with
      script := (data, len, room), offset := 0, seen := 0xffffffff, fault := 0 } : View).fields
      main) := by
  have effect : GoEffect p writerAssert H a.sp [(vm + word 176, 88)] 0 m heap :=
    (e.part 176 88 (by decide)).own (.head _) writes
  have old (off k : Nat) (x : Word) (mem : (off, k, x) ∈ v.fields main)
      (gap : off + k ≤ 176 ∨ 264 ≤ off) : readLE heap (vm + word off) k = x :=
    (writes.read fun r one => by
      obtain rfl := List.mem_singleton.mp one
      have low := e.inside _ mem
      exact fields_apart (by dsimp only at *; omega) (by dsimp only; omega)
        (by dsimp only at *; omega)).trans
      (e.fields _ mem)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fresh
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at f1 f2 f3 f4 f5 f6 f7
  refine ⟨⟨e.whole.1, e.whole.2.1.mono fun _ s => s.grown effect.grown, e.whole.2.2⟩,
    fun r mem => (e.own r mem).after effect.grown, e.table.after effect.grown, e.apart,
    fun q mem => ?_, fun q mem => ?_⟩
  · simp only [View.fields, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact old _ _ _ (by field_mem) (by dsimp only; decide) | skip
    · exact f1
    · exact f2
    · exact f3
    · exact f4
    · exact (Next.readFour _ _).symm.trans (congrArg (BitVec.zeroExtend 64) f5)
    · exact f6
    exact f7
  have now := List.mem_map_of_mem (f := fun r : Nat × Nat × Word => r.1 + r.2.1) mem
  obtain ⟨r, old, eq⟩ := List.mem_map.mp (show _ ∈ (v.fields main).map
    fun r : Nat × Nat × Word => r.1 + r.2.1 from now)
  exact (show r.1 + r.2.1 = q.1 + q.2.1 from eq) ▸ e.inside r old

/-- Step sets the tokenizer to the start of the selected script. -/
theorem install (b : Stage p H layout rs sp g depth I start first
      (links sp vm bp ra) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I vm 440 first)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (tables : Opcodes p I start) (deep : 128 ≤ depth) (run : Runs (here + 1478) sp g s)
    (r2 : s.regs 2 = 0 ∧ s.regs 0 = 0 ∧ s.regs 1 = 0)
    (slice : s.regs 8 = data ∧ s.regs 9 = len ∧ s.regs 6 = room) :
    CheckedArrives p s fun u => Runs (here + 1765) sp g u ∧
      Stage p H layout rs sp g depth I start first (links sp vm bp ra)
        cost u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main
        (({ v with script := (data, len, room), offset := 0, seen := 0xffffffff, fault := 0 } :
        View).fields
          main) := by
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
  have safe : DisjointRead (sp - word 128) 440 here btcdAMD64EngineStep.size :=
    area_apart (a := ⟨sp, depth, layout.top⟩) ⟨code.2.1.1, fun i hi => f.off _ (code.2.1.2 i hi)⟩
      deep (by dsimp only [Layout.top]; omega)
  have away : DisjointRead (sp - word 128) 440 vm 440 :=
    area_apart (a := ⟨sp, depth, layout.top⟩) own.off deep
      (by dsimp only [Layout.top]; omega)
  have outside : DisjointRead vm 440 here btcdAMD64EngineStep.size := by
    intro i hi
    exact own.apart _ (code.2.1.2 i hi)
  have flag := user.read (tables.barrier.mono fun _ h => h.1)
  obtain ⟨pc, r, fl, m, fs⟩ := s
  obtain ⟨rfl, stack, thread, lo, hi⟩ := run
  dsimp only at stack thread lo hi r2 slice b e k f text
  have top := stack.trans base.symm
  refine arrives_bind (Execute.clearTemp text ex safe write top lo hi) fun t1 ⟨pc1, regs1, fs1,
    mem1⟩ => ?_
  obtain ⟨_, r1, f1, m1, _⟩ := t1
  dsimp only at pc1 regs1 fs1 mem1
  subst pc1 regs1 fs1 mem1
  have near : DisjointRead (sp - word 128) 320 here btcdAMD64EngineStep.size :=
    fun i hi => le_trans (by decide) (safe i hi)
  have text1 : Mapped here btcdAMD64EngineStep (Execute.clearScratch m (sp - word 128)) :=
    (Changes.framed (cleared m (sp - word 128)) (.head [])).mapped (.single near) text
  refine arrives_bind (Execute.initTemp text1 ex safe write (by simpa [put] using top)
    (by simpa [put] using r2.1) (by simpa [put] using r2.2.1) (by simpa [put] using r2.2.2))
    fun t2 ⟨pc2, regs2, fs2, mem2⟩ => ?_
  obtain ⟨_, _, f2, m2, _⟩ := t2
  dsimp only at pc2 regs2 fs2 mem2
  subst pc2 regs2 fs2 
  have mem2 : m2 = Execute.initScratch (Execute.clearScratch m (sp - word 128)) (sp - word 128)
      data len room := by simpa [put, slice.1, slice.2.1, slice.2.2] using mem2
  have writes := mem2 ▸ Execute.scratch_framed m (sp - word 128) data len room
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
    (user.write own.write) read away flag (tables.now k2.frame).2 (by simpa [put] using top)
    rfl dest) fun u ⟨pc3, stack3, thread3, fs3, lo3, hi3, mem3⟩ => ?_
  have writes3 : Changes [(vm + word 176, 88)] m2 u.mem :=
    .framed (mem3 ▸ Execute.lockCopy_framed m2 (sp - word 128) vm) (.head _)
  have fresh : Scan.Fresh u.mem (vm + 176) data len room := by
    rw [mem3, mem2]
    exact Execute.fresh_lockCopy ..
  have effect : GoEffect p writerAssert H sp [(vm + word 176, 88)] 0 m2 u.mem :=
    (e2.part 176 88 (by decide)).own (.head _) writes3
  have b3 := b2.change (qs := [(vm + 176, 112)]) (n := 0) (effect.mono fun q mem => ?_)
    (fun q mem => by
      rw [List.mem_singleton.mp mem]
      exact mine _ (.tail _ (.tail _ (.head _))))
    (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact e2.own _ (.tail _ (.tail _ (.head _))))
    (of_decide_eq_true rfl) (Nat.zero_le _)
  · exact ⟨by rw [pc3]; decide, u, .refl, ⟨pc3, stack3.trans base, thread3.trans thread,
      lo3.trans lo, hi3.trans hi⟩, b3, e2.restart writes3 fresh⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; decide⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
