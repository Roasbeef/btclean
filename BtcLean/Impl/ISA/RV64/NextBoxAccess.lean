import BtcLean.Impl.ISA.RV64.NextMalformedAccess
import BtcLean.Impl.ISA.RV64.ErrorRuntime

/-!
  # Checked RV64 error conversion after a failed token

  The runtime contracts supply a concatenated string and a copy
  of the value passed to convT. Between these calls the linked
  tokenizer stores code 27 and the two string words in its frame.

  Checked claims:
  * The three stores and the convT trampoline are checked.
  * The runtime returns the boxed error at the selected continuation.
    The path records the two requests and both responses.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions}

/-- The first external response returns to the selected string
continuation. The next external transition starts only after a checked
trace to the linked convT entry with the local error value. -/
def ViaError (p : Permissions) (respond : State → Option State) (why : PushFailure)
    (s t : State) : Prop :=
  ∃ a b, s.pc = btcdRV64ConcatString4Base ∧
    Text.Mapped btcdRV64ConcatString4Base btcdRV64ConcatString4 s.mem ∧
    respond s = some a ∧ a.pc = afterConcat why ∧ CheckedTrace p a b ∧
    b.pc = btcdRV64ConvTBase ∧ Text.Mapped btcdRV64ConvTBase btcdRV64ConvT b.mem ∧
    b.regs 1 = afterBox why ∧ b.regs 10 = errorType btcdRV64ErrorITab ∧
    b.regs 11 = s.regs 2 + 80 ∧ ErrorValueAt b.mem (b.regs 11) (a.regs 10) (a.regs 11) ∧
    respond b = some t

/-- Every continuation after concatstring4 passes the type from the linked
itab and a pointer to code 27 and the two returned words to runtime.convT. -/
theorem checked_box (r : Nat → Word) (m : Memory) (why : PushFailure)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable (r 2) 104) (aligned : (r 2).toNat % 8 = 0)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 2) 104 btcdRV64NextBase btcdRV64Next.size)
    (jump : Text.Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (safe : DisjointRead (r 2) 104 btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline.size) :
    CheckedArrives p ⟨afterConcat why, r, m⟩ (fun t => t.pc = btcdRV64ConvTBase ∧
      t.mem = errorValue m (r 2) (r 10) (r 11) ∧
      t.regs 1 = afterBox why ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = errorType btcdRV64ErrorITab ∧ t.regs 11 = r 2 + 80 ∧
      ErrorValueAt t.mem (t.regs 11) (r 10) (r 11)) := by
  have code := mapped_store (off := 80) (n := 8) (v := 27) text (by decide) mapped
  have ptr := mapped_store (off := 88) (n := 8) (v := r 10) text (by decide) code
  have len := mapped_store (off := 96) (n := 8) (v := r 11) text (by decide) ptr
  have valid := (error_framed m (r 2) (r 10) (r 11)).mapped
    (safe.storeField 80 24 (by decide)) jump
  cases why <;> dsimp only [afterConcat] <;> rv_block mapped <;>
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩ <;>
    rv_block code <;>
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩ <;>
    rv_block ptr <;>
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩ <;>
    rv_block len <;>
    change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _ <;>
    rv_block valid <;>
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, error_fields ..⟩

/-- From a reached string call, any runtime satisfying the two contracts
yields the boxed error at the right PC and preserves the protected frame
apart from the caller's three stores. -/
theorem checked_box_of_concat {respond : State → Option State} {protect : Word → Prop}
    {start s : State} {sp g : Word} {op : UInt8} {why : PushFailure}
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 104) (aligned : sp.toNat % 8 = 0)
    (runtime : ErrorRuntime respond protect p.readable start sp g)
    (path : CheckedTrace p start s)
    (pc : s.pc = btcdRV64ConcatString4Base) (args : ConcatArgs s.mem sp g op why s.regs)
    (names : Names s.mem btcdRV64OpcodesBase rvData) (perm : Permitted p.readable rvData)
    (concat : Text.Mapped btcdRV64ConcatString4Base btcdRV64ConcatString4 s.mem)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next s.mem)
    (jump : Text.Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline s.mem)
    (box : Text.Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem)
    (code : Span protect btcdRV64NextBase btcdRV64Next.size)
    (stub : Span protect btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (callee : Span protect btcdRV64ConvTBase btcdRV64ConvT.size)
    (localArea : Span protect (sp + 80) 24) (access : Span p.readable (sp + 80) 24)
    (text : DisjointRead sp 104 btcdRV64NextBase btcdRV64Next.size)
    (stubSafe : DisjointRead sp 104 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (boxSafe : DisjointRead sp 104 btcdRV64ConvTBase btcdRV64ConvT.size) :
    ∃ t, ViaError p respond why s t ∧ t.pc = afterBox why ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ Outside protect (sp + 80) 24 s.mem t.mem ∧
      PackedError protect p.readable t.mem (t.regs 10) (message s.mem (strings s.regs)) := by
  have prefixPath : Through step (ErrorCall respond) start s :=
    Through.native (CheckedTrace.reaches path)
  obtain ⟨buf, inputs⟩ := args.input names perm
  obtain ⟨link, stack, thread, _⟩ := args
  obtain ⟨⟨q, r, m⟩, first, ⟨dest, frameEq, goroutine, kept⟩, made⟩ :=
    (runtime s prefixPath stack thread why).1 pc link concat buf inputs
  dsimp only at dest frameEq goroutine kept made
  rw [link] at dest
  subst q
  rw [stack] at frameEq
  rw [thread] at goroutine
  have toLocal := prefixPath.tail (b := s) (c := ⟨afterConcat why, r, m⟩)
    (.inr ⟨.inl ⟨pc, concat⟩, first⟩)
  obtain ⟨b, between, entry, memory, ra, rsp, bg, ty, src, value⟩ :=
    checked_box r m why ex jumpEx (by rwa [frameEq]) (by rwa [frameEq])
      (kept.mapped code mapped) (by rwa [frameEq])
      (kept.mapped stub jump) (by rwa [frameEq])
  rw [frameEq] at memory rsp src
  rw [goroutine] at bg
  have toBox := toLocal.trans (Through.native (CheckedTrace.reaches between))
  have writes : ISA.Scan.Framed m b.mem (sp + 80) 24 := by
    rw [memory]
    exact error_framed m sp (r 10) (r 11)
  have valid := writes.mapped (boxSafe.storeField 80 24 (by decide)) (kept.mapped callee box)
  obtain ⟨t, second, ⟨ret, out, tg, saved⟩, copied⟩ :=
    (runtime b toBox rsp bg why).2 entry ra valid ty src (by rwa [src])
      (r 10) (r 11) made.1 value
  refine ⟨t, ?_, ret.trans ra, out.trans rsp, tg.trans bg, outside_of_calls kept writes saved,
    (made.framed writes localArea).packed copied⟩
  exact ⟨⟨afterConcat why, r, m⟩, b, pc, concat, first, rfl, between, entry, valid, ra, ty,
    by rwa [stack], value, second⟩

end BtcLean.Impl.ISA.RV64.Next
