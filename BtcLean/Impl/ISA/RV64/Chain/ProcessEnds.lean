import BtcLean.Impl.ISA.RV64.Chain.Go.NewInputs
import BtcLean.Impl.ISA.RV64.Chain.HoldNext
import BtcLean.Impl.ISA.RV64.Chain.ProcessOutcome
import BtcLean.Impl.ISA.RV64.Chain.ProcessStop

/-!
  # btcd's ProcessBlock is about to return

  Checked claims:
  * `ProcessStop.ends`: the state before one of the returns.
  * `ProcessEnds.trans`: a later part of the function can end it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function is at one of its returns in the state `o`, and its results are in the frame.
Since the entry it may have made the objects `N`, which are inputs now, and the storage can be
different. -/
def ProcessEnds (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (H : HoldSite) (times : Nat → Prop) (c : CoinState) (depth : Nat) (back x fl : Word)
    (T : Hash256 → List BlockHeader) (P : Orphans) (B : BtcLean.Block)
    (behind : List BtcLean.Block → Prop) (o : State) : Prop :=
  ∃ (a : ProcessExit) (S' : Given) (N : List (Word × Nat)) (A : Activation)
    (old ks : List (Word × Nat)) (s' : BestStore) (t' : Word) (W' : Word → Word) (c' : CoinState)
    (ms' os' : List (Word × Nat)) (f' : List (BitVec 8) → Word) (T' : Hash256 → List BlockHeader)
    (k' : Nat) (P' : Orphans), o.pc = a.start ∧ NewInputs G H.entry.mem S S' N ∧
      HoldNext G H A old ∧ ProcessStop G V C O S' ⟨A, old, ks, o.mem, H.b, H.i, H.v, H.sp⟩ s' t' W'
        c' depth 0 back x fl ms' os' f' T' k' P' o.regs o.mem ∧
      ProcessOutcome C times c T P x B behind (readLE o.mem (H.sp + 60#64) 1)
        (readLE o.mem (H.sp + 72#64) 8) c' T' P'

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S S' : Given}
  {H H' : HoldSite} {ks cs ms os N : List (Word × Nat)} {s : BestStore} {t : Word}
  {W : Word → Word} {c c' : CoinState} {depth k : Nat} {back x fl : Word} {i : Nat}
  {f : List (BitVec 8) → Word} {T T' : Hash256 → List BlockHeader} {P P' : Orphans}
  {B : BtcLean.Block} {behind : List BtcLean.Block → Prop} {times : Nat → Prop} {o : State}

/-- The function is at one of its returns. -/
theorem ProcessStop.ends (a : ProcessExit) (at_ : o.pc = a.start)
    (h : ProcessStop G V C O S { H with kept := ks, base := o.mem } s t W c' depth 0 back x fl ms os
      f T' k P' o.regs o.mem)
    (out : ProcessOutcome C times c T P x B behind (readLE o.mem (H.sp + 60#64) 1)
      (readLE o.mem (H.sp + 72#64) 8) c' T' P') :
    ProcessEnds G V C O S H times c depth back x fl T P B behind o :=
  ⟨a, S, [], H.entry, H.old, ks, s, t, W, c', ms, os, f, T', k, P', at_, .nil, .refl, h, out⟩

/-- A later part of the function can end it. -/
theorem ProcessEnds.trans (next : HoldNext G H H'.entry H'.old)
    (inputs : NewInputs G H.entry.mem S S' N) (same : H'.b = H.b ∧ H'.i = H.i ∧ H'.v = H.v ∧
      H'.sp = H.sp) (live : ∀ x, G.heap.live H.entry.mem x → G.heap.live H'.entry.mem x)
    (few : i ≤ c.count)
    (h : ProcessEnds G V C O S' H' times { c with count := i } depth back x fl T P B behind o) :
    ProcessEnds G V C O S H times c depth back x fl T P B behind o := by
  obtain ⟨a, S₂, N', A, old, ks, s', t', W', c', ms', os', f', T', k', P', at_, inputs', next',
    stop, out⟩ := h
  obtain ⟨b, i', v, sp⟩ := same
  rw [b, i', v, sp] at stop
  rw [sp] at out
  exact ⟨a, S₂, N ++ N', A, old, ks, s', t', W', c', ms', os', f', T', k', P', at_,
    inputs.trans inputs' live, next.trans next', stop, out.less few⟩

end BtcLean.Impl.ISA.RV64.Chain
