import BtcLean.Impl.ISA.LoopEngineArea
import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.RV64.LoopNextCode
import BtcLean.Impl.ISA.ScriptStack

/-!
  # Step installs the tokenizer of the next script on RV64

  Step loads the slice record of the script, builds a tokenizer record in its
  frame and copies it into the engine.

  Checked claims:
  * If the script with the current index exists, then Step returns nil and the
    tokenizer in the engine is before the first opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Execute (installed readyTemporary)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- What the code between two scripts needs: the frames of Step and of the loop,
the linked code, and the engine outside of the stack. -/
structure Frames (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm : Word) (m : Memory) : Prop where
  /-- The stack area of the loop, and its inputs. -/
  frame : GoFrame p H a g I m m
  /-- The size of the area. -/
  area : 256 ≤ a.depth ∧ 40 ≤ a.top
  /-- Step. -/
  step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep)
  /-- The write barrier is off. -/
  barrier : BarrierOff p I m
  /-- The engine can be read and written. -/
  engine : Span p.readable vm 440 ∧ Span p.writable vm 440 ∧ vm.toNat % 8 = 0
  /-- It lies outside of the stack. -/
  off : Span a.Off vm 440

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm back table text : Word}
  {I : Word → Prop} {m heap : Memory} {r : Nat → Word} {i k cap : Nat} {script : List UInt8}

namespace Frames

/-- The frame of Step below the entry. -/
theorem lower (h : Frames p H a g I vm m) :
    GoFrame p H (a.callee 256 (a.depth - 256) 296) g I m m :=
  h.frame.callee (by have := h.area.1; omega) (by have := h.area.2; omega) rfl

/-- The frame does not meet the engine. -/
theorem apart (h : Frames p H a g I vm m) : DisjointRead vm 440 (a.sp - word 256) 296 := by
  have low := h.frame.held.apart_low h.off h.area.1 (n := 296) (by have := h.area.2; omega)
  exact low.flip

/-- The frame can be read and written. -/
theorem spans (h : Frames p H a g I vm m) :
    Span p.readable (a.sp - word 256) 296 ∧ Span p.writable (a.sp - word 256) 296 ∧
      (a.sp - word 256).toNat % 8 = 0 := by
  have low := h.lower
  exact ⟨low.held.base low.held.read, low.held.base low.held.write, low.aligned⟩

/-- The facts survive changes that spare the inputs. -/
theorem after {rs : List (Word × Nat)} {cost : Nat} (h : Frames p H a g I vm m)
    (spent : GoSpent H a.sp rs cost m heap) (spare : ∀ x, I x → Outside rs x) :
    Frames p H a g I vm heap := by
  have f := spent.frame h.frame spare
  exact { h with
    frame := f.rebase
    step := ⟨h.step.1, h.step.2.1, f.mapped h.step.2.1 h.step.2.2⟩
    barrier := ⟨h.barrier.1, h.barrier.2.1, (f.read h.barrier.2.1).trans h.barrier.2.2⟩ }

end Frames

/-- Step installs the tokenizer record and returns. -/
theorem places (h : Frames p H a g I vm m) (stack : r 2 = a.sp - word 256)
    (saved : readLE m (a.sp - word 256 + word 248) 8 = vm + 176)
    (link : readLE m (a.sp - word 256) 8 = back)
    (zeros : r 5 = 0 ∧ r 9 = 0 ∧ r 10 = 0) (slice : r 7 = text ∧ r 8 = word i ∧ r 6 = word cap) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 982, r, m⟩ fun t =>
      t.pc = back &&& ~~~1 ∧ t.regs 2 = a.sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        t.regs 11 = 0 ∧ Changes [(a.sp - word 136, 88), (vm + 176, 88)] m t.mem ∧
        TokenAt vm text i cap 0 t.mem ∧ readLE t.mem (vm + 208) 4 = 0xffffffff := by
  obtain ⟨read, write, align⟩ := h.spans
  have barrierOff := h.lower.apart h.barrier.2.1 (off := 0) (k := 296)
    (show 0 + 296 ≤ 296 by decide)
  rw [show (a.callee 256 (a.depth - 256) 296).sp + word 0 = a.sp - word 256 from
    BitVec.add_zero _] at barrierOff
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, mem1⟩ := Execute.placeLocking h.step.2.2 h.step.1
    (codeAway h.engine.2.1 h.step.1.2) (codeAway write h.step.1.2) read write align h.engine.2.1
    h.engine.2.2 barrierOff h.barrier.1 h.barrier.2.2 h.apart stack saved zeros.1 zeros.2.1
    zeros.2.2
  have image := path.mapped h.step.2.2 h.step.1.2
  dsimp only at pc1 sp1 g1 mem1
  rw [slice.1, slice.2.1, slice.2.2] at mem1
  subst pc1
  have changes : Changes [(a.sp - word 136, 88), (vm + 176, 88)] m m1 := by
    rw [mem1]
    refine .trans (.framed (Execute.readyTemporary_framed m (a.sp - word 256) text (word i)
      (word cap)) ?_) (.framed (Execute.installed_only _ _ vm) (.tail _ (.head _)))
    rw [show a.sp - word 256 + 120 = a.sp - word 136 by rw [word, word]; bv_omega]
    exact .head _
  have fresh := Execute.installed_fresh m (a.sp - word 256) vm text (word i) (word cap) h.apart
  rw [← mem1] at fresh
  have link1 : readLE m1 (a.sp - word 256) 8 = back := by
    refine (changes.read fun q mem => ?_).trans link
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have := ScriptStack.parts_apart (a.sp - word 256) (i := 0) (n := 8) (j := 120) (k := 88)
        (.inl (by decide)) (by decide)
      rw [show a.sp - word 256 + word 120 = a.sp - word 136 by rw [word, word, word]; bv_omega,
        show a.sp - word 256 + word 0 = a.sp - word 256 from BitVec.add_zero _] at this
      exact this
    · have := (h.apart.storeField 176 88 (by decide)).field 0 8 (by decide)
      rwa [show a.sp - word 256 + BitVec.ofNat 64 0 = a.sp - word 256 from BitVec.add_zero _]
        at this
  obtain ⟨t, more, pc2, sp2, g2, ten, eleven, mem2⟩ := Stepping.goes_on image h.step.1 sp1
    (slot_first 8 read align (by decide) (by decide)) link1
  refine ⟨t, path.trans more, pc2, ?_, g2.trans g1, ten, eleven, by rwa [mem2], ?_⟩
  · rw [sp2]
    exact BitVec.sub_add_cancel _ _
  rw [mem2]
  obtain ⟨one, two, three, four, five, six, _⟩ := fresh
  simp only [BitVec.add_assoc] at two three four five six
  exact ⟨⟨one, two, three, four, six⟩, word_four (n := 0xffffffff) five (by decide)⟩

/-- What Step leaves when it goes on with a script: it returns nil, the engine
is not done, and the tokenizer is before the first opcode. -/
def Installed (a : StackArea) (g vm back text : Word) (cap : Nat) (script : List UInt8)
    (m : Memory) (t : State) : Prop :=
  t.pc = back &&& ~~~1 ∧ t.regs 2 = a.sp ∧ t.regs 27 = g ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
    Changes [(a.sp - word 136, 88), (vm + 168, 8), (vm + 176, 88)] m t.mem ∧
    readLE t.mem (vm + 168) 8 = 0 ∧ TokenAt vm text script.length cap 0 t.mem ∧
    readLE t.mem (vm + 208) 4 = 0xffffffff

/-- Step installs the script with the current index. -/
theorem installs (h : Frames p H a g I vm m) (self : r 5 = vm) (width : r 8 = 24)
    (stack : r 2 = a.sp - word 256) (thread : r 27 = g)
    (index : readLE m (vm + 152) 8 = word i) (count : readLE m (vm + 136) 8 = word k)
    (small : k < 2 ^ 63) (more : i < k) (list : readLE m (vm + 128) 8 = table)
    (version : readLE m (vm + 80) 2 = 0) (entry : ScriptAt p I m table i text cap script)
    (own : GoOwned p H a I (vm + 168) 8 m) (keeps : Keeps back vm a.sp m) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 862, r, m⟩
      (Installed a g vm back text cap script m) := by
  obtain ⟨read, write, align⟩ := h.spans
  refine Stepping.arrives (Stepping.loads h.step.2.2 h.step.1 self width h.engine.1 h.engine.2.1
    h.engine.2.2 index count small more list version (entry.record.1.mono fun _ s => s.1)
    entry.lined (fun x lt => own.apart _ (entry.record.1.2 x lt).2) entry.record.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, z5, z9, z10, one, two, three, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 z5 z9 z10 one two three mem1
  subst pc1
  have writes : Changes [(vm + 168, 8)] m m1 := by
    rw [mem1]
    exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  have h1 : Frames p H a g I vm m1 := h.after (.store own (.head _) writes) fun x mem q one => by
    obtain rfl := List.mem_singleton.mp one
    exact own.apart x mem
  have keep (off : Nat) (fits : off + 8 ≤ 296) :
      readLE m1 (a.sp - word 256 + word off) 8 = readLE m (a.sp - word 256 + word off) 8 :=
    writes.read (.single ((h.apart.storeField 168 8 (by decide)).field off 8 fits))
  have zero : a.sp - word 256 + word 0 = a.sp - word 256 := BitVec.add_zero _
  have k0 := keep 0 (by decide)
  rw [zero] at k0
  refine Stepping.arrives (places h1 (sp1.trans stack) ((keep 248 (by decide)).trans keeps.2.1)
    (k0.trans keeps.1) ⟨z5, z9, z10⟩ ⟨one, two, three⟩)
    fun t ⟨pc2, sp2, g2, ten, eleven, changes, token, position⟩ => ?_
  refine ⟨t, .refl, pc2, sp2, g2.trans (g1.trans thread), ten, eleven, ?_, ?_, token, position⟩
  · refine (writes.mono fun q mem => ?_).trans (changes.mono fun q mem => ?_)
    · rw [List.mem_singleton.mp mem]
      exact .tail _ (.head _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto
  · refine (changes.read fun q mem => ?_).trans (by rw [mem1]; exact Scan.read_eight _ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have := h.apart.flip.storeField 120 88 (by decide) |>.field 168 8 (by decide)
      rwa [show a.sp - word 256 + BitVec.ofNat 64 120 = a.sp - word 136 by
        rw [word, word]; bv_omega] at this
    · exact ScriptStack.parts_apart vm (i := 168) (n := 8) (j := 176) (k := 88) (.inl (by decide))
        (by decide)

end BtcLean.Impl.ISA.RV64.Loop
