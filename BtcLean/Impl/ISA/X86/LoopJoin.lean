import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.GoInputs
/-!
  # runtime.concatstring4 called from x86-64 code

  btcd's OP_ELSE and OP_ENDIF join four strings for the message of their error.
  The contract says that the call returns and changes nothing that its caller
  owns. It says nothing about the string.

  Checked claims:
  * A routine continues after such a call with its frame in place.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The size of the four strings in the argument registers. -/
def fourSize (r : Nat → Word) : Nat :=
  (r 1).toNat + (r 6).toNat + (r 9).toNat + (r 11).toNat

/-- The library serves every join of four readable strings without a buffer of
the caller, if there is room for the result. It spills its nine arguments to
the frame of the caller. -/
def JoinsFour (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 80 btcdAMD64ConcatString4Base btcdAMD64ConcatString4 I start s →
    s.regs 0 = 0 → Span p.readable (s.regs 3) (s.regs 1).toNat →
    Span p.readable (s.regs 7) (s.regs 6).toNat → Span p.readable (s.regs 8) (s.regs 9).toNat →
    Span p.readable (s.regs 10) (s.regs 11).toNat →
    H.charge (fourSize s.regs) ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 72)] (H.charge (fourSize s.regs))
        s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret : Word}
  {depth d cost n : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {post : State → Prop}

/-- A routine joins four strings. -/
theorem join_call (joins : JoinsFour p lib H d) (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64ConcatString4Base ret sp g m u)
    (text : Linked p I start (btcdAMD64ConcatString4Base, btcdAMD64ConcatString4))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47) (buffer : u.regs 0 = 0)
    (one : Span p.readable (u.regs 3) (u.regs 1).toNat)
    (two : Span p.readable (u.regs 7) (u.regs 6).toNat)
    (three : Span p.readable (u.regs 8) (u.regs 9).toNat)
    (four : Span p.readable (u.regs 10) (u.regs 11).toNat) (size : fourSize u.regs = n)
    (room : cost + H.charge n ≤ H.room first) (avoid : Avoid l [(0, 72)] L.top)
    (fits : 72 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge n) t.mem → Served p lib post t) :
    Served p lib post u := by
  subst size
  have some' : 8 ≤ depth := by omega
  have slots : 80 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  refine (joins I start u (at_.enter h.frame text deep slots canonical) buffer one two three four
    (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, effect⟩ => ?_
  exact next t (at_.back back) (h.called at_ some' effect avoid fits)

end BtcLean.Impl.ISA.X86.Loop
