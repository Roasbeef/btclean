import BtcLean.Impl.ISA.RV64.Chain.Model.BoxLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.SaveCalls
import BtcLean.Impl.ISA.RV64.Chain.Model.UndoCalls

/-!
  # The simple program with coins

  The library of this program has the functions of the simple library and those for the coins.
  The function `View` of the database is at the address of the package `ffldb`.

  Checked claims:
  * `coined_box`: this program meets the contracts for a btcutil.Block.
  * `coined_save`: it meets the contracts for saving a block.
  * `coined_library`: it meets the contracts of the runtime, of `math/big`, of the
    small functions, of the block index and of the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- The functions for the coins. -/
noncomputable def coinTable (D : Ledger) : List (Word × (State → State)) :=
  [(0x2fc0d0#64, checkCoins D), (0x2dfc20#64, countCoins D), (0x2f5ac8#64, nothing),
    (0x2def70#64, connectCoins), (0x34beb0#64, viewCoins), (0x2b9910#64, hashCoins D),
    (0x2f8c90#64, nothing), (0x2f8268#64, nothing), (0x2f7f60#64, nothing),
    (0x2df5a0#64, removeCoins), (0x2ed5c8#64, nothing)]

/-- The function at an address. -/
noncomputable def coinServe (D : Ledger) (pc : Word) : State → State :=
  ((coinTable D ++ table).lookup pc).getD id

/-- The program with this library. -/
noncomputable def coined (D : Ledger) : Program := program (coinServe D)

variable {D : Ledger} {b : Word}

/-- It meets the contracts for the block index. -/
theorem coined_index : IndexLibrary (coined D) indexMaps :=
  indexLibrary (fun _ _ => rfl) (fun _ type => ite_eq_left type) rfl rfl rfl rfl

/-- It meets the contracts for a btcutil.Block. -/
theorem coined_box : BoxLibrary (coinServe D) :=
  ⟨runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, bigLibrary rfl rfl rfl,
    bigArithmetic rfl rfl rfl rfl rfl, hashLibrary rfl, messageLibrary rfl rfl rfl,
    digestLibrary rfl, clock rfl, blockLibrary rfl rfl,
    setLibrary (fun _ ⟨_, _, type⟩ => ite_eq_right (setType_ne_states type)) fun _ node states =>
      (ite_eq_right node).trans (ite_eq_right states), sortLibrary rfl rfl, tokenLibrary rfl rfl,
    rfl⟩

/-- It meets the contracts for saving a block. -/
theorem coined_save : SaveLibrary (coined D) indexMaps (ledger D) b 0x34bfc0#64 :=
  saveLibrary rfl rfl

/-- One program meets all contracts that btcd's connectBestChain needs. -/
theorem coined_library : Runtime (coined D) ∧ BigLibrary (coined D) ∧ BlockLibrary (coined D) ∧
    IndexLibrary (coined D) indexMaps ∧ CoinLibrary (coined D) indexMaps (ledger D) b ∧
      UndoLibrary (coined D) indexMaps (ledger D) b 0x34beb0#64 :=
  ⟨runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, bigLibrary rfl rfl rfl,
    blockLibrary rfl rfl, coined_index, coinLibrary coined_index rfl rfl rfl rfl,
    undoLibrary rfl rfl rfl rfl rfl rfl⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
