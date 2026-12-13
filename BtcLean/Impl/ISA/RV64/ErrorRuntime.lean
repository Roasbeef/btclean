import BtcLean.Impl.ISA.RV64.Publish
import BtcLean.Impl.ISA.PackedError
import BtcLean.Impl.ISA.WithCalls

/-!
  # The two RV64 runtime calls on a failed push

  The external function is arbitrary subject to its ABI and allocation
  contracts. An external edge requires the exact function entry, mapped
  symbol bytes and the result of this function. The intervening code is
  fetched from memory, including the linker trampoline.

  Checked claims:
  * The two calls produce a boxed copy of code 27 and the concatenated
    description at the correct continuation with the stack and goroutine
    restored. Protected reads outside the local copy are preserved.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

/-- Only the two mapped runtime entries may take an external edge. -/
def ErrorCall (respond : State → Option State) (s t : State) : Prop :=
  ((s.pc = btcdRV64ConcatString4Base ∧
    Text.Mapped btcdRV64ConcatString4Base btcdRV64ConcatString4 s.mem) ∨
   (s.pc = btcdRV64ConvTBase ∧ Text.Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem)) ∧
  respond s = some t

/-- A helper returns to the caller's link and preserves SP, g and
the caller-designated live bytes. -/
def Resumes (protect : Word → Prop) (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧
  Keeps protect s.mem t.mem

/-- At reachable calls from this frame, the two helpers return their
specified data, with enough memory and no relocation of the stack.
Neither contract refers to the tokenizer's Boolean result. -/
def ErrorRuntime (respond : State → Option State) (protect readable : Word → Prop)
    (start : State) (sp g : Word) : Prop :=
  ∀ s, Through step (ErrorCall respond) start s → s.regs 2 = sp → s.regs 27 = g →
    ∀ why : PushFailure,
    (s.pc = btcdRV64ConcatString4Base → s.regs 1 = afterConcat why →
      Text.Mapped btcdRV64ConcatString4Base btcdRV64ConcatString4 s.mem →
      s.regs 10 = 0 → ConcatInput readable (strings s.regs) →
      ∃ t, respond s = some t ∧ Resumes protect s t ∧
        MadeString protect readable s.mem t.mem (strings s.regs) (t.regs 10) (t.regs 11)) ∧
    (s.pc = btcdRV64ConvTBase → s.regs 1 = afterBox why →
      Text.Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem →
      s.regs 10 = errorType btcdRV64ErrorITab → s.regs 11 = sp + 80 →
      Span readable (s.regs 11) 24 → ∀ ptr len : Word, Storage protect readable ptr len.toNat →
      ErrorValueAt s.mem (s.regs 11) ptr len →
      ∃ t, respond s = some t ∧ Resumes protect s t ∧
        Boxed protect readable s.mem t.mem (t.regs 10) ptr len)

/-- From a reached string call, any runtime satisfying the two contracts
yields the boxed error at the right PC and preserves the protected frame
apart from the caller's three stores. -/
theorem box_of_concat {respond : State → Option State} {protect readable : Word → Prop}
    {start s : State} {sp g : Word} {op : UInt8} {why : PushFailure}
    (runtime : ErrorRuntime respond protect readable start sp g)
    (path : Through step (ErrorCall respond) start s)
    (pc : s.pc = btcdRV64ConcatString4Base) (args : ConcatArgs s.mem sp g op why s.regs)
    (names : Names s.mem btcdRV64OpcodesBase rvData) (perm : Permitted readable rvData)
    (concat : Text.Mapped btcdRV64ConcatString4Base btcdRV64ConcatString4 s.mem)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next s.mem)
    (jump : Text.Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline s.mem)
    (box : Text.Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem)
    (code : Span protect btcdRV64NextBase btcdRV64Next.size)
    (stub : Span protect btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (callee : Span protect btcdRV64ConvTBase btcdRV64ConvT.size)
    (localArea : Span protect (sp + 80) 24) (access : Span readable (sp + 80) 24)
    (text : DisjointRead sp 104 btcdRV64NextBase btcdRV64Next.size)
    (stubSafe : DisjointRead sp 104 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (boxSafe : DisjointRead sp 104 btcdRV64ConvTBase btcdRV64ConvT.size) :
    ∃ t, Through step (ErrorCall respond) start t ∧ t.pc = afterBox why ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ Outside protect (sp + 80) 24 s.mem t.mem ∧
      PackedError protect readable t.mem (t.regs 10) (message s.mem (strings s.regs)) := by
  obtain ⟨buf, inputs⟩ := args.input names perm
  obtain ⟨link, stack, thread, _⟩ := args
  obtain ⟨⟨q, r, m⟩, first, ⟨dest, frameEq, goroutine, kept⟩, made⟩ :=
    (runtime s path stack thread why).1 pc link concat buf inputs
  dsimp only at dest frameEq goroutine kept made
  rw [link] at dest
  subst q
  rw [stack] at frameEq
  rw [thread] at goroutine
  have toLocal := path.tail (b := s) (c := ⟨afterConcat why, r, m⟩)
    (.inr ⟨.inl ⟨pc, concat⟩, first⟩)
  obtain ⟨b, between, entry, memory, ra, rsp, bg, ty, src, value⟩ :=
    enter_box r m why (kept.mapped code mapped) (by rwa [frameEq])
      (kept.mapped stub jump) (by rwa [frameEq])
  rw [frameEq] at memory rsp src
  rw [goroutine] at bg
  have toBox := toLocal.trans (Through.native between)
  have writes : ISA.Scan.Framed m b.mem (sp + 80) 24 := by
    rw [memory]
    exact error_framed m sp (r 10) (r 11)
  have valid := writes.mapped (boxSafe.storeField 80 24 (by decide)) (kept.mapped callee box)
  obtain ⟨t, second, ⟨ret, out, tg, saved⟩, copied⟩ :=
    (runtime b toBox rsp bg why).2 entry ra valid ty src (by rwa [src])
      (r 10) (r 11) made.1 value
  exact ⟨t, toBox.tail (.inr ⟨.inr ⟨entry, valid⟩, second⟩), ret.trans ra, out.trans rsp,
    tg.trans bg, outside_of_calls kept writes saved, (made.framed writes localArea).packed copied⟩

end BtcLean.Impl.ISA.RV64.Next
