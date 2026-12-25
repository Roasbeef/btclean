import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.RV64.LoopForward
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # Step copies the stack after the first script of a P2SH input on RV64

  Checked claims:
  * From the return of DropN, Step sets the index to one and calls getStack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.ScriptHash (frameKept saveCall saving)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- What the copy of the stack needs: the code of getStack and the allocator. -/
structure SaveCode (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (m : Memory) : Prop where
  /-- The allocator for arrays. -/
  alloc : MakesTables p lib H
  /-- getStack. -/
  get : Linked p I m (btcdRV64GetStackBase, btcdRV64GetStack)
  /-- The jump to the allocator. -/
  jump : Linked p I m (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
  /-- The entry of the allocator. -/
  body : Linked p I m (btcdRV64MakeSliceBase, btcdRV64MakeSlice)
  /-- The type record of the rows. -/
  desc : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
    Span I btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
    Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {r : Nat → Word}
  {link back : Word}

/-- A callee of Step that works in its stack area keeps the saved words of the two
frames. It may use the lowest `low` bytes of Step's frame. The word at the bottom
is the return address of Step. -/
theorem Frames.called {p : Permissions} {H : GoHeap} {a : StackArea} {g vm : Word}
    {I : Word → Prop} {low cost : Nat} (h : Frames p H a g I vm m) (few : low ≤ 248)
    (s : StackArea.Step H (a.callee 256 (a.depth - 256) low) cost m heap)
    (bottom : readLE heap (a.sp - word 256) 8 = readLE m (a.sp - word 256) 8)
    (keeps : Keeps back vm a.sp m) (hold : Holding link vm a.sp m) :
    Keeps back vm a.sp heap ∧ Holding link vm a.sp heap := by
  have words (off : Nat) (above : low ≤ off) (fits : off + 8 ≤ 296) :
      readLE heap (a.sp - word 256 + word off) 8 = readLE m (a.sp - word 256 + word off) 8 :=
    frameKept (a := a.callee 256 (a.depth - 256) 296) h.lower s above fits
  have up (off : Nat) : a.sp - word 256 + word (256 + off) = a.sp + word off := by
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have one := words (256 + 0) (by omega) (by decide)
  have two := words (256 + 32) (by omega) (by decide)
  rw [up] at one two
  rw [show a.sp + word 0 = a.sp from BitVec.add_zero _] at one
  exact ⟨⟨bottom.trans keeps.1, (words 248 few (by decide)).trans keeps.2.1,
    (words 264 (by omega) (by decide)).trans keeps.2.2⟩, one.trans hold.1, two.trans hold.2⟩

/-- The words of the engine that Step changes before it calls getStack. -/
def countWords (vm : Word) : List (Word × Nat) := [(vm + 376, 8), (vm + 152, 16)]

/-- Step counts the script and calls getStack. -/
theorem copy_asks (h : Ready (j.under 256) w m) (top : 40 ≤ w.a.top)
    (code : StepCode j.p w.I m) (first : j.pl.index = 0)
    (marked : readLE m (j.pl.vm + 82) 1 = 1)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (keeps : Keeps back j.pl.vm w.a.sp heap)
    (hold : Holding link j.pl.vm w.a.sp heap) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 292, r, heap⟩ fun t =>
      t.pc = btcdRV64GetStackBase ∧ t.regs 1 = btcdRV64EngineStepBase + 332 ∧
        t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ t.regs 10 = j.pl.vm + 288 ∧
        Frames j.p j.H w.a w.g w.I j.pl.vm t.mem ∧ Keeps back j.pl.vm w.a.sp t.mem ∧
        Holding link j.pl.vm w.a.sp t.mem ∧
        GoSpent j.H w.a.sp (advanceWords j.pl) 0 heap t.mem ∧
        readLE t.mem (j.pl.vm + 152) 8 = 1 ∧ readLE t.mem (j.pl.vm + 328) 8 = 0 ∧
        readLE t.mem (j.pl.vm + 376) 8 = 0 := by
  have own : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 m :=
    fun q mem => h.advance_own q mem
  have own' : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 heap :=
    fun q mem => (own q mem).after spent.grown
  have sub : ∀ q ∈ altWords j.pl, q ∈ advanceWords j.pl := fun q mem => by
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have h0 := (h.frames top code).after spent fun x mem q one => (own q (sub q one)).apart x mem
  obtain ⟨read, write, align⟩ := h0.spans
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨same, list, program⟩ : (∀ x, w.I x → heap x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := h.alt_kept spent
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m heap :=
    spent.wider sub le_rfl
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have fixed (off k : Nat) (fits : off + k ≤ 128) :
      readLE heap (j.pl.vm + word off) k = readLE m (j.pl.vm + word off) k :=
    Taproot.read_kept same ((e.fixed (j.pl.vm, 128) (.head _)).field off k fits)
  have index : readLE heap (j.pl.vm + 152) 8 = 0 :=
    (part (off := 128) 24 8 list (by decide) (by decide)).trans (by
      rw [show (j.pl.vm + word (128 + 24)) = j.pl.vm + 152 from rfl, e.index.1, first]
      rfl)
  -- Step counts the script and calls getStack.
  refine Stepping.arrives (saveCall h0.step.2.2 h0.step.1 (codeAway h0.engine.2.1 h0.step.1.2) read
    align h0.engine.1 h0.engine.2.1 h0.engine.2.2 stack keeps.2.2 index
    ((fixed 82 1 (by decide)).trans marked)) fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, arg2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 arg2 mem2
  subst pc2
  have writes2 : Changes (countWords j.pl.vm) heap m2 := by
    rw [mem2]
    refine .trans (.trans (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
      (.store (base := j.pl.vm + 152) (size := 16) (off := 8) (.tail _ (.head _)) (by decide) ?_ _
        _)) (.store (base := j.pl.vm + 152) (size := 16) (off := 0) (.tail _ (.head _)) (by decide)
        (BitVec.add_zero _).symm _ _)
    rw [BitVec.add_assoc]
    rfl
  have mine (q : Word × Nat) (mem : q ∈ countWords j.pl.vm) :
      q ∈ advanceWords j.pl := by
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have spent2 : GoSpent j.H w.a.sp (countWords j.pl.vm) 0 heap m2 :=
    .changed (k := 136) (n := 88) h0.frame (writes2.mono fun q mem => .tail _ mem)
      (by have := h0.area.1; omega) (by decide) fun x at_ q one => owned_free (own' q (mine q one))
        at_
  have h2 := h0.after spent2 fun x mem q one => (own' q (mine q one)).apart x mem
  obtain ⟨keeps2, hold2⟩ := h0.words (writes2.mono fun q mem => .tail _ mem) (fun q mem => by
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨376, rfl, show 376 + 8 ≤ 440 by decide⟩
    · exact ⟨152, rfl, show 152 + 16 ≤ 440 by decide⟩) keeps hold
  refine ⟨_, .refl, rfl, link2, sp2, g2.trans thread, arg2, h2, keeps2, hold2,
    spent2.wider mine le_rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [mem2]
    exact Scan.read_eight _ _ _
  · refine (writes2.read fun r mem => ?_).trans none
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fields_apart j.pl.vm (i := 328) (n := 8) (j := 376) (k := 8) (by decide) (by decide)
    · exact fields_apart j.pl.vm (i := 328) (n := 8) (j := 152) (k := 16) (by decide) (by decide)
  · dsimp only
    rw [mem2]
    simp (disch := decide) only [saving, Execute.resetCounters, DisjointRead.read_field,
      Scan.read_eight, BitVec.ofNat_eq_ofNat]

end BtcLean.Impl.ISA.RV64.Loop
