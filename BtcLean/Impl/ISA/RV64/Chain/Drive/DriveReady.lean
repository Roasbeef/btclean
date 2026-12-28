import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveModel
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # What holds at each call of `ActivateBestChain`, and what a call gives back

  Each function that `ActivateBestChain` calls may use two mebibytes of the stack. It may change
  its stack, the ranges of the node and the further ranges that the caller names. All other bytes
  in use stay as they are.

  A call may give the node new ranges. These are apart from every range in use that was apart from
  the old ones (`Grows`).
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type}

/-- The range `q` is apart from all of the ranges `parts`. -/
def Outer (parts : List (Word × Nat)) (q : Word × Nat) : Prop := ∀ s ∈ parts, Apart s q

/-- The range `q` is inside one of the ranges `parts`. -/
def Held (parts : List (Word × Nat)) (q : Word × Nat) : Prop := ∃ s ∈ parts, Part q s

/-- A range in use that was apart from the ranges `old` is apart from the ranges `new`. -/
def Grows (H : Heap (Data p)) (old new : List (Word × Nat)) (m : Memory) : Prop :=
  ∀ q : Word × Nat, H.Owned m q.1 q.2 → Outer old q → Outer new q

/-- The stack at each call. -/
structure DriveReady (p : Permissions) (H : Heap (Data p)) (M : DriveModel σ) (s : σ)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The stack of the callee. -/
  stack : Owned p.readable p.writable 16 (r 2 - 2097152#64, 2097152)
  /-- It is in use. -/
  used : H.Owned m (r 2 - 2097152#64) 2097152
  /-- It is apart from the node. -/
  clear : Outer (M.parts s) (r 2 - 2097152#64, 2097152)

/-- With an even return address, the call of the function at `f` returns. It changes only its
stack, the blocks `gone` that
it returns, the ranges `extra` and the node. The node is then in some state that `post`
describes. -/
def DriveDoes (p : Permissions) (lib : Library) (H : Heap (Data p)) (M : DriveModel σ) (s : σ)
    (f : Word) (r : Nat → Word) (m : Memory) (gone extra : List (Word × Nat))
    (post : σ → (Nat → Word) → Memory → Prop) : Prop :=
  (r 1).toNat % 2 = 0 → Leads p lib ⟨f, r, m⟩ (Handed H ⟨f, r, m⟩
    ((r 2 - 2097152#64, 2097152) :: (gone ++ extra ++ M.parts s)) fun q heap =>
      Frozen p m heap ∧ (∀ x, H.taken m x → Outside (gone ++ M.parts s) x → H.taken heap x) ∧
        ∃ t, Grows H (M.parts s) (M.parts t) m ∧ post t q heap)

end BtcLean.Impl.ISA.RV64.Chain
