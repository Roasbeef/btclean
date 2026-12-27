import BtcLean.Impl.ISA.X86.Chain.Go.Database
import BtcLean.Impl.ISA.X86.Chain.Model.Images
import BtcLean.Impl.ISA.X86.Chain.Model.Runtime

/-!
  # A database in the simple program on x86-64

  The block index of btcd has a database as an interface value. The simple
  library has a function at the address of the method `Update` of the package
  `ffldb`. It saves nothing and returns nil.

  Checked claims:
  * `database`: an index whose first word points to the table of `ffldb` meets
    the contract of the database.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows)
open BtcLean.Impl.ISA.RV64.Go (Constant Given IndexView)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The table of the methods of a database of the package `ffldb`. -/
abbrev databaseTable : Word := 0xb04f20#64

variable {serve : Word → State → State} {S : Given} {V : IndexView} {i : Word}

/-- The index at `i` has a database. -/
theorem database (at_ : serve 0x82d380#64 = nothing)
    (method : Constant S updateMethod.1 updateMethod.2) (even : i.toNat % 8 = 0)
    (fits : i.toNat + 16 ≤ 2 ^ 47) (own : Within S.I (i, 16))
    (table : readLE S.start i 8 = databaseTable) :
    Database (program serve) V S i 0x82d380#64 where
  shown := (low_small fits).shown ⟨even, fits.trans (by decide), fun _ _ => trivial⟩
  own := own
  shown' := by
    rw [table]
    exact (low_small (by decide)).shown ⟨by decide, by decide, fun _ _ => trivial⟩
  own' := by
    rw [table]
    exact method.own
  method := by
    rw [table]
    exact Pinned.read_words (l := [0x82d380#64]) method.mapped (i := 0) (by decide)
  canonical := show (0x82d380#64).toNat < 2 ^ 47 by decide
  update S r g m fs hs K ready _ _ _ _ _ _ :=
    leads_back at_ rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      fun some => absurd rfl some

end BtcLean.Impl.ISA.X86.Chain.Model
