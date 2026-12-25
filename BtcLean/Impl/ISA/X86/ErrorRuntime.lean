import BtcLean.Impl.ISA.X86.Publish
import BtcLean.Impl.ISA.PackedError
import BtcLean.Impl.ISA.WithCalls

/-!
  # The two x86-64 runtime calls on a failed push

  The external function is arbitrary subject to its ABI and allocation
  contracts. An external edge requires the exact function entry, mapped
  symbol bytes and the result of this function. Each return must consume
  the actual stack word written by CALL.

  Checked claims:
  * The two calls produce a boxed copy of code 27 and the concatenated
    description at the correct continuation. The caller recovers RSP,
    RBP, g, the segment base, XMM15 and protected reads outside scratch.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)

/-- Only the two mapped runtime entries may take an external edge. -/
def ErrorCall (respond : State → Option State) (s t : State) : Prop :=
  ((s.pc = btcdAMD64ConcatString4Base ∧
    Mapped btcdAMD64ConcatString4Base btcdAMD64ConcatString4 s.mem) ∨
   (s.pc = btcdAMD64ConvTBase ∧ Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem)) ∧
  respond s = some t

/-- A helper pops the link, preserving RBP, g, FS, the Go zero register
and the caller-designated live bytes. -/
def Resumes (protect : Word → Prop) (s t : State) : Prop :=
  t.pc = readLE s.mem (s.regs 4) 8 ∧ t.regs 4 = s.regs 4 + 8 ∧
  t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
  t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧ Keeps protect s.mem t.mem

/-- The string is the reply of the runtime to an earlier request for a message. -/
def Joined (respond : State → Option State) (readable : Word → Prop) (ptr len : Word) : Prop :=
  ∃ s t, s.pc = btcdAMD64ConcatString4Base ∧ ConcatInput readable (strings s.regs) ∧
    respond s = some t ∧ t.regs 0 = ptr ∧ t.regs 3 = len

/-- At reachable calls from this frame, the two helpers return their
specified data, with enough memory and no relocation of the stack.
The second helper only has to copy an error whose string comes from the
first one. Neither contract refers to the tokenizer's Boolean result. -/
def ErrorRuntime (respond : State → Option State) (protect readable : Word → Prop)
    (start : State) (sp bp g fs : Word) : Prop :=
  ∀ s, Through step (ErrorCall respond) start s → s.regs 4 = sp - 8 →
    s.regs 5 = bp → s.regs 14 = g → s.fsBase = fs → s.regs 46 = 0 → s.regs 47 = 0 →
    ∀ why : PushFailure,
    (s.pc = btcdAMD64ConcatString4Base → readLE s.mem (s.regs 4) 8 = afterConcat why →
      Mapped btcdAMD64ConcatString4Base btcdAMD64ConcatString4 s.mem →
      s.regs 0 = 0 → ConcatInput readable (strings s.regs) →
      ∃ t, respond s = some t ∧ Resumes protect s t ∧
        MadeString protect readable s.mem t.mem (strings s.regs) (t.regs 0) (t.regs 3)) ∧
    (s.pc = btcdAMD64ConvTBase → readLE s.mem (s.regs 4) 8 = afterBox why →
      Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem →
      s.regs 0 = errorType btcdAMD64ErrorITab → s.regs 3 = sp + 80 →
      Span readable (s.regs 3) 24 → ∀ ptr len : Word, Storage protect readable ptr len.toNat →
      Joined respond readable ptr len → ErrorValueAt s.mem (s.regs 3) ptr len →
      ∃ t, respond s = some t ∧ Resumes protect s t ∧
        Boxed protect readable s.mem t.mem (t.regs 0) ptr len)

/-- The error copy and pushed link preserve reads outside the scratch area. -/
theorem saved_frame (m : Memory) (sp ptr len ra : Word) :
    Framed m (store64 (errorValue m sp ptr len) (sp - 8) ra) (sp - 8) 112 := by
  intro a n safe
  have copy : DisjointRead (sp + 80) 24 a n := by
    have part := safe.storeField 88 24 (by decide)
    rwa [BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show -(8 : Word) + BitVec.ofNat 64 88 = 80 by decide] at part
  have slot : Apart (sp - 8) a n := fun i hi => le_trans (by decide : 8 ≤ 112) (safe i hi)
  exact (slot.read_store _ _).trans (error_framed m sp ptr len _ _ copy)

/-- From a reached string call, any runtime satisfying the two contracts
yields the boxed error at the right PC and preserves the protected frame
outside the local scratch area. -/
theorem box_of_concat {respond : State → Option State} {protect readable : Word → Prop}
    {start s : State} {sp bp g fs : Word} {op : UInt8} {why : PushFailure} {heap : Memory}
    (runtime : ErrorRuntime respond protect readable start sp bp g fs)
    (path : Through step (ErrorCall respond) start s)
    (pc : s.pc = btcdAMD64ConcatString4Base) (seg : s.fsBase = fs)
    (pushed : s.mem = store64 heap (sp - 8) (afterConcat why))
    (args : ConcatArgs heap sp bp g 0 0 op why s.regs)
    (names : Names heap btcdAMD64OpcodesBase amdData) (perm : Permitted readable amdData)
    (concat : Mapped btcdAMD64ConcatString4Base btcdAMD64ConcatString4 s.mem)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next s.mem)
    (box : Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem)
    (code : Span protect btcdAMD64NextBase btcdAMD64Next.size)
    (callee : Span protect btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (localArea : Span protect (sp + 80) 24) (access : Span readable (sp + 80) 24)
    (slot : Span protect (sp - 8) 8)
    (text : DisjointRead sp 104 btcdAMD64NextBase btcdAMD64Next.size)
    (boxSafe : DisjointRead (sp - 8) 112 btcdAMD64ConvTBase btcdAMD64ConvT.size) :
    ∃ t, Through step (ErrorCall respond) start t ∧ t.pc = afterBox why ∧
      t.regs 4 = sp ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ Outside protect (sp - 8) 112 s.mem t.mem ∧
      PackedError protect readable t.mem (t.regs 0) (message s.mem (strings s.regs)) := by
  obtain ⟨buf, inputs⟩ := args.input names perm
  obtain ⟨stack, base, thread, lo, hi, _⟩ := args
  have link : readLE s.mem (s.regs 4) 8 = afterConcat why := by
    rw [pushed, stack, readLE_store64]
  obtain ⟨⟨q, r, f, m, segment⟩, first,
    ⟨dest, frameEq, rbp, goroutine, segEq, low, high, kept⟩, made⟩ :=
    (runtime s path stack base thread seg lo hi why).1 pc link concat buf inputs
  dsimp only at dest frameEq rbp goroutine segEq low high kept made
  rw [link] at dest
  rw [seg] at segEq
  subst q segment
  rw [stack, BitVec.sub_add_cancel] at frameEq
  have toLocal := path.tail (c := ⟨afterConcat why, r, f, m, fs⟩)
    (.inr ⟨.inl ⟨pc, concat⟩, first⟩)
  obtain ⟨b, between, entry, memory, rsp, bp', bg, bseg, l, h, ty, src, value⟩ :=
    enter_box r f m fs why (kept.mapped code mapped) (by rwa [frameEq])
  rw [frameEq] at memory rsp src
  have toBox := toLocal.trans (Through.native between)
  have ra : readLE b.mem (b.regs 4) 8 = afterBox why := by
    rw [memory, rsp, readLE_store64]
  have writes : Framed m b.mem (sp - 8) 112 := by
    rw [memory]
    exact saved_frame _ _ _ _ _
  have valid := writes.mapped boxSafe (kept.mapped callee box)
  have bb := bp'.trans (rbp.trans base)
  have gg := bg.trans (goroutine.trans thread)
  have ll := l.trans (low.trans lo)
  have hh := h.trans (high.trans hi)
  obtain ⟨t, second, ⟨ret, out, tb, tg, tf, tl, th, saved⟩, copied⟩ :=
    (runtime b toBox rsp bb gg bseg ll hh why).2 entry ra valid ty src (by rwa [src])
      (r 0) (r 3) made.1 ⟨s, _, pc, inputs, first, rfl, rfl⟩ value
  have str : MadeString protect readable s.mem b.mem (strings s.regs) (r 0) (r 3) := by
    rw [memory]
    have store : Framed (errorValue m sp (r 0) (r 3))
        (store64 (errorValue m sp (r 0) (r 3)) (sp - 8) (afterBox why)) (sp - 8) 8 :=
      fun _ _ safe => safe.read_store _ _
    exact (made.framed (error_framed m sp (r 0) (r 3)) localArea).framed store slot
  rw [rsp, BitVec.sub_add_cancel] at out
  exact ⟨t, toBox.tail (.inr ⟨.inr ⟨entry, valid⟩, second⟩), ret.trans ra, out, tb.trans bb,
    tg.trans gg, tf.trans bseg, tl.trans ll, th.trans hh, outside_of_calls kept writes saved,
    str.packed copied⟩

end BtcLean.Impl.ISA.X86.Next
