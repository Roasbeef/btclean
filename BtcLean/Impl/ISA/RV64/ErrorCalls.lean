import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TaprootJumps
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.TaprootSeat
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The conversion of a script error in btcd on RV64

  A function of btcd that fails builds the error in its frame and calls
  runtime.convT, which copies it to the heap. The verdict of the verifier does
  not depend on the text or the code of an error. The contract therefore says
  only what the call may change.

  Checked claims:
  * The trampoline of the linker reaches the conversion with the same
    arguments.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every conversion of a script error for which there is
room. Each call may use `depth` bytes of stack. -/
def ErrorCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 24 btcdRV64ConvTBase btcdRV64ConvT I start s →
    s.regs 10 = btcdRV64ScriptErrorTypeBase →
    Text.Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType s.mem →
    Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size →
    (s.regs 11).toNat % 8 = 0 → Source p H ⟨s.regs 2, depth, 24⟩ s.mem (s.regs 11) 24 →
    H.charge 24 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 16)] (H.charge 24) s.mem t.mem

namespace Taproot

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g b : Word}
  {depth cost top e off : Nat} {I : Word → Prop} {start first : Memory} {l : Fields}
  {s : State} {area : List (Nat × Nat)} {post : State → Prop}

/-- A routine calls the conversion of the error at the offset `off` of its frame
and expects it back at `b`. -/
def Raises (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap) (sp g : Word)
    (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (cost off : Nat) (b : Word)
    (t : State) : Prop :=
  ReadyIn top area p H sp g depth I start first btcdRV64ConvTTrampolineBase l cost t ∧
    t.regs 1 = b ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = sp + word off

/-- A routine with a frame of `size` bytes has returned an error. -/
def Fails (size : Nat) (sp g link : Word) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + word size ∧ t.regs 27 = g ∧ t.regs 10 ≠ 0

/-- One store to the error value in the frame. -/
macro "rv_error_step " h:ident seat:ident text:ident ex:ident code:ident o:num : tactic =>
  `(tactic|
    (rv_window $text $ex
     simp only [($h).stack]
     refine Taproot.put $seat $code $o 8 (of_decide_eq_true rfl) (by decide) (by decide)
       (fun _ => Scan.read_eight _ _ _) fun _ $seat $text => ?_
     have $seat := ($seat).forget fun _ mem => List.mem_cons_of_mem _ mem))

/-- The trampoline to the conversion. -/
theorem hopError (code : Linked p I start (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline)) :
    Hops p I start btcdRV64ConvTTrampolineBase btcdRV64ConvTBase := by
  intro m r same
  have text : Text.Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m := fun i hi =>
    (same _ (code.2.1.2 i hi)).trans (code.2.2 i hi)
  have ex := code.1
  dsimp only at ex
  rv_window text ex
  exact ⟨_, .refl, by dsimp only; decide, fun k ne => by simp [put_apply, ne], rfl⟩

/-- The routine converts an error that it built in its frame. -/
theorem ReadyIn.convert
    (h : ReadyIn top area p H sp g depth I start first btcdRV64ConvTTrampolineBase l cost s)
    (jump : Linked p I start (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
    (code : Linked p I start (btcdRV64ConvTBase, btcdRV64ConvT))
    (type : Constant p I start (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType))
    (calls : ErrorCalls p lib H e) (deep : e ≤ depth) (ret : s.regs 1 = b)
    (even : b &&& ~~~1 = b) (tag : s.regs 10 = btcdRV64ScriptErrorTypeBase)
    (at_ : s.regs 11 = sp + word off) (line : off % 8 = 0) (away : 24 ≤ off)
    (inside : off + 24 ≤ top) (avoid : Avoid l [(8, 16)] top) (within : Within [(8, 16)] area)
    (room : cost + H.charge 24 ≤ H.room first)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first b l (cost + H.charge 24) t →
      Served p lib post t) : Served p lib post s := by
  have frame := h.locals.frame
  refine .block (from_pc h.pc (hopError jump s.mem s.regs frame.same)) fun u ⟨upc, regs, um⟩ => ?_
  have hu : ReadyIn top area p H sp g depth I start first btcdRV64ConvTBase l cost u :=
    h.goto ⟨upc, (regs 2 (by decide)).trans h.stack, (regs 27 (by decide)).trans h.thread⟩ um
  have ret' := (regs 1 (by decide)).trans ret
  have at' := (regs 11 (by decide)).trans at_
  have align := frame.aligned
  have source := Source.slot frame deep away inside
  refine (calls I start u (hu.enter code ret' even deep (by omega))
    ((regs 10 (by decide)).trans tag)
    (type.now hu.locals.frame) type.1 ?_ (by rw [at', um, hu.stack]; exact source) (by
      have := hu.locals.effect.grown.room; omega)).run fun t ⟨back, effect⟩ =>
    next t (hu.reply ret' back effect avoid within (by omega))
  rw [at', BitVec.toNat_add, word, BitVec.toNat_ofNat]
  dsimp only at align
  omega

end Taproot

end BtcLean.Impl.ISA.RV64
