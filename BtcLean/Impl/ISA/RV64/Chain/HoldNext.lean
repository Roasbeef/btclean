import BtcLean.Impl.ISA.RV64.Chain.Go.Returned
import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.HoldSite

/-!
  # The rest of a function as a run of its own

  A function can turn its new objects into inputs. Then the rest of the function runs with more
  inputs. This structure says that the return of the rest is the return of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Go

/-- The rest of the function of `H` started in `A` with the storage `old`. -/
structure HoldNext (G : Program) (H : HoldSite) (A : Activation) (old : List (Word × Nat)) :
    Prop where
  /-- The stack is the same. -/
  base : A.base = H.entry.base
  /-- What is new for the rest is new for the function up to its storage. -/
  fresh : ∀ r m, Fresh G A.mem m old r → Fresh G H.entry.mem m H.old r
  /-- The return of the rest is the return of the function. -/
  ends : ∀ (pc : Word) (u : Nat → Word) (out : (Nat → Word) → Memory → Prop) (o : State),
    u 2 = H.entry.base →
    Returned G ⟨pc, u, A.mem⟩ A.writes A.cost out o →
      Returned G ⟨pc, u, H.entry.mem⟩ H.entry.writes H.entry.cost out o

/-- The rest of the rest is a rest of the function. -/
theorem HoldNext.trans {G : Program} {H H' : HoldSite} {A : Activation} {old : List (Word × Nat)}
    (h : HoldNext G H H'.entry H'.old) (h' : HoldNext G H' A old) : HoldNext G H A old :=
  ⟨h'.base.trans h.base, fun r m new => h.fresh r m (h'.fresh r m new), fun pc u out o base back =>
    h.ends pc u out o base (h'.ends pc u out o (base.trans h.base.symm) back)⟩

/-- A function is its own rest. -/
theorem HoldNext.refl {G : Program} {H : HoldSite} : HoldNext G H H.entry H.old :=
  ⟨rfl, fun _ _ => id, fun _ _ _ _ _ => id⟩

end BtcLean.Impl.ISA.RV64.Chain
