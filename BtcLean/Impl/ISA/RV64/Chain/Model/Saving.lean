import BtcLean.Impl.ISA.RV64.Chain.Go.Database
import BtcLean.Impl.ISA.RV64.Chain.Model.Images
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime

/-!
  # A database in the simple program

  The block index of btcd has a database as an interface value. The simple
  library has a function at the address of the method `Update` of the package
  `ffldb`. It saves nothing and returns nil.

  Checked claims:
  * `database`: an index whose first word points to the table of `ffldb` meets
    the contract of the database.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The table of the methods of a database of the package `ffldb`. -/
abbrev databaseTable : Word := 0x5db888#64

variable {serve : Word → State → State} {S : Given} {V : IndexView} {i : Word}

/-- The index at `i` has a database. -/
theorem database (at_ : serve 0x345d00#64 = nothing)
    (method : Constant S updateMethod.1 updateMethod.2) (even : i.toNat % 8 = 0)
    (fits : i.toNat + 16 ≤ 2 ^ 64) (own : Within S.I (i, 16))
    (table : readLE S.start i 8 = databaseTable) :
    Database (program serve) V S i 0x345d00#64 where
  shown := ⟨even, fits, fun _ _ => trivial⟩
  own := own
  shown' := by
    rw [table]
    exact ⟨by decide, by decide, fun _ _ => trivial⟩
  own' := by
    rw [table]
    exact method.own
  method := by
    rw [table]
    exact Pinned.read_words (l := [0x345d00#64]) method.mapped (i := 0) (by decide)
  even := by decide
  update _ _ _ _ _ _ _ _ _ _ _ _ :=
    leads_serve at_ .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
      fun some => absurd rfl some)

end BtcLean.Impl.ISA.RV64.Chain.Model
