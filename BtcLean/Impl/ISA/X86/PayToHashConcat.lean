import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.GoInputs

/-!
  # runtime.concatstring2 called from x86-64 code

  btcd's AbstractVerify joins two strings for the message of its error. The
  contract says that the call returns and changes nothing that its caller owns.
  It says nothing about the string.

  Checked claims:
  * A routine continues after such a call with its frame in place.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every join of two readable strings without a buffer of
the caller, if there is room for the result. It spills its five arguments to
the frame of the caller. -/
def Concats (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdAMD64ConcatString2Base btcdAMD64ConcatString2 I start s →
    s.regs 0 = 0 → Span p.readable (s.regs 3) (s.regs 1).toNat →
    Span p.readable (s.regs 7) (s.regs 6).toNat →
    H.charge ((s.regs 1).toNat + (s.regs 6).toNat) ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)]
        (H.charge ((s.regs 1).toNat + (s.regs 6).toNat)) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret x y : Word}
  {depth d cost j k : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {post : State → Prop}

/-- A routine joins two strings. -/
theorem concat_call (concats : Concats p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64ConcatString2Base ret sp g m u)
    (text : Linked p I start (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47) (buffer : u.regs 0 = 0)
    (at1 : u.regs 3 = x) (len1 : (u.regs 1).toNat = j) (at2 : u.regs 7 = y)
    (len2 : (u.regs 6).toNat = k) (one : Span p.readable x j) (two : Span p.readable y k)
    (room : cost + H.charge (j + k) ≤ H.room first) (avoid : Avoid l [(0, 40)] L.top)
    (fits : 40 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge (j + k)) t.mem →
      Served p lib post t) : Served p lib post u := by
  subst at1 len1 at2 len2
  have some' : 8 ≤ depth := by omega
  have slots : 48 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  refine (concats I start u (at_.enter h.frame text deep slots canonical) buffer one two (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, effect⟩ => ?_
  exact next t (at_.back back) (h.called at_ some' effect avoid fits)

end BtcLean.Impl.ISA.X86.PayToHash
