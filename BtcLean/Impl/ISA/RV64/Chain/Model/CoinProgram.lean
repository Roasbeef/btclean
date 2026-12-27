import BtcLean.Impl.ISA.RV64.Chain.Model.Library
import BtcLean.Impl.ISA.RV64.Chain.Model.UndoCalls

/-!
  # The simple program with coins

  The library of this program has the functions of the simple library and those for the coins.
  The function `View` of the database is at the address of the package `ffldb`.

  Checked claims:
  * `coined_library`: this program meets the contracts of the runtime, of `math/big`, of the
    small functions, of the block index and of the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- The functions for the coins. -/
noncomputable def coinTable (D : Ledger) : List (Word × (State → State)) :=
  [(0x2f6538#64, checkCoins D), (0x2dd748#64, countCoins D), (0x2f0a58#64, nothing),
    (0x2dcaf8#64, connectCoins), (0x345bf0#64, viewCoins), (0x2b7490#64, hashCoins),
    (0x2f3460#64, nothing), (0x2f29f8#64, nothing), (0x2f26f0#64, nothing),
    (0x2dd0d0#64, removeCoins)]

/-- The function at an address. -/
noncomputable def coinServe (D : Ledger) (pc : Word) : State → State :=
  ((coinTable D ++ table).lookup pc).getD id

/-- The program with this library. -/
noncomputable def coined (D : Ledger) : Program := program (coinServe D)

variable {D : Ledger} {b : Word}

/-- It meets the contracts for the block index. -/
theorem coined_index : IndexLibrary (coined D) indexMaps :=
  indexLibrary rfl (fun _ type => ite_eq_left type) rfl rfl rfl rfl

/-- One program meets all contracts that btcd's connectBestChain needs. -/
theorem coined_library : Runtime (coined D) ∧ BigLibrary (coined D) ∧ BlockLibrary (coined D) ∧
    IndexLibrary (coined D) indexMaps ∧ CoinLibrary (coined D) indexMaps (ledger D) b ∧
      UndoLibrary (coined D) indexMaps (ledger D) b 0x345bf0#64 :=
  ⟨runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, bigLibrary rfl rfl rfl,
    blockLibrary rfl rfl, coined_index, coinLibrary coined_index rfl rfl rfl rfl,
    undoLibrary rfl rfl rfl rfl rfl rfl⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
