import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The conversion of a script error in btcd on x86-64

  A function of btcd that fails builds the error in its frame and calls
  runtime.convT, which copies it to the heap. The verdict of the verifier does
  not depend on the text or the code of an error. The contract therefore says
  only what the call may change.

  Checked claims:
  * The routine that calls the conversion keeps the known words of its frame.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every conversion of a script error for which there is
room. Each call may use `depth` bytes of stack. -/
def ErrorCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 24 btcdAMD64ConvTBase btcdAMD64ConvT I start s →
    s.regs 0 = btcdAMD64ScriptErrorTypeBase →
    Mapped btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType s.mem →
    Span p.readable btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType.size →
    Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 3) 24 → H.charge 24 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] (H.charge 24) s.mem t.mem

/-- The routine converts an error that it built in its frame. -/
theorem Taproot.ReadyIn.convert {p : Permissions} {lib : Library} {H : GoHeap} {sp g b : Word}
    {depth cost top e off : Nat} {I : Word → Prop} {start first : Memory} {l : Fields}
    {s : State} {area : List (Nat × Nat)} {post : State → Prop}
    (h : ReadyIn top area p H sp g depth I start first (Calls btcdAMD64ConvTBase b sp g) l cost s)
    (code : Linked p I start (btcdAMD64ConvTBase, btcdAMD64ConvT))
    (type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType))
    (calls : ErrorCalls p lib H e) (deep : 8 + e ≤ depth)
    (tag : s.regs 0 = btcdAMD64ScriptErrorTypeBase) (at_ : s.regs 3 = sp + word off)
    (away : 16 ≤ off) (inside : off + 24 ≤ top) (avoid : Avoid l [(0, 16)] top)
    (within : Within [(0, 16)] area) (room : cost + H.charge 24 ≤ H.room first)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first (Runs b sp g) l
      (cost + H.charge 24) t → Served p lib post t) : Served p lib post s := by
  have frame := h.locals.frame
  refine (calls I start s (h.run.enter frame code deep (by omega)) tag (type.now frame) type.1 ?_
    (by have := h.locals.effect.grown.room; omega)).run fun t ⟨back, effect⟩ =>
      next t (h.reply (by omega) back effect avoid within (by omega))
  rw [at_]
  exact h.run.slot (k := 16) frame deep away inside

end BtcLean.Impl.ISA.X86
