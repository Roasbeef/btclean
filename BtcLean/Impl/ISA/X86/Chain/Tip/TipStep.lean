import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRest
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipStep
import BtcLean.Impl.ISA.X86.Chain.Step.CallReady

/-!
  # A call of a function that `ConnectTip` or `DisconnectTip` needs on x86-64

  These functions of Core change the set of coins before they change the active chain. So the
  claim about such a function is about the phase of this change, as on RV64.

  Checked claims:
  * `TipDoes` states what a call needs and what it returns. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The program calls a function of the node in the phase `f`. The function may use 1020 KiB of
the stack. -/
abbrev TipReady (p : Permissions) (H : Heap (UserData p)) (C : TipRest H) (K : ChainPlace)
    (m0 : Memory) (c : Nat) (f : TipPhase) (i : Stage) (V : ChainView) (R E : List (Word × Nat))
    (r : Nat → Word) (m : Memory) : Prop :=
  CallReady p H (C.at f) K m0 c 1044480 i V R E r m

/-- The function at `pc` does its work and returns in some phase. It keeps the stage `i` and the
chain selection. -/
abbrev TipTurns (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (c : Nat) (i : Stage) (V : ChainView) (R E : List (Word × Nat)) (pc : Word)
    (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (out : TipPhase → TipClaim) : Prop :=
  Leads p lib ⟨pc, r, g, m, fs⟩ (Handed H ⟨pc, r, g, m, fs⟩
    (callStack 1044480 r :: (E ++ nodeParts K V R)) fun q heap => ∃ f i' V' R' E',
      NodeStep (user p) H (C.at f) K c 1044480 V R E (stackTop r) m
        (fun q i' V' _ E' heap => i' = i ∧ Calm K V V' ∧ out f q E' heap) q heap i' V' R' E')

/-- The function returns in the phase `f`. -/
abbrev TipDoes (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (c : Nat) (f : TipPhase) (i : Stage) (V : ChainView)
    (R E : List (Word × Nat)) (pc : Word) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
    (out : TipClaim) : Prop :=
  TipTurns p lib H C K c i V R E pc r g m fs fun f' q E' heap => f' = f ∧ out q E' heap

end BtcLean.Impl.ISA.X86.Chain
