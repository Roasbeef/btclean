import BtcLean.Impl.ISA.RV64.Chain.Shape
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # A set with one more address on RV64

  Checked claims:
  * `Extended.since`: the new node was not in use at an earlier time either.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Wide

/-- The nodes of the tree `t'` hold the address `k` and the addresses in `t`. One node is new.
The program did not use its memory in `m`. -/
def Extended {ok : Word → Prop} (H : Heap ok) (m : Memory) (t : Shape) (key : Word → Word)
    (k : Word) (t' : Shape) (key' : Word → Word) : Prop :=
  (t'.list.map key').Perm (k :: t.list.map key) ∧
    ∃ a, t'.list.Perm (a :: t.list) ∧ Unused H m (a, 40)

variable {ok : Word → Prop} {H : Heap ok} {m mid : Memory} {t t' : Shape} {key key' : Word → Word}
  {k : Word} {S : List (Word × Nat)} {c : Nat}

/-- The new node was not in use at an earlier time either. -/
theorem Extended.since (h : Extended H mid t key k t' key') (step : Since H [] S c m mid) :
    Extended H m t key k t' key' :=
  h.imp_right fun ⟨a, perm, new⟩ => ⟨a, perm, new.since step⟩

end BtcLean.Impl.ISA.RV64.Chain
