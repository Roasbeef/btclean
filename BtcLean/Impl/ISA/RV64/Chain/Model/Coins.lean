import BtcLean.Impl.ISA.RV64.Chain.CoinRuntime
import BtcLean.Impl.ISA.RV64.Chain.Model.CoinServices
import BtcLean.Impl.ISA.RV64.Chain.Model.Library

/-!
  # One program for the coins

  The coin functions call the runtime, the script tokenizer, the hash functions,
  the maps and the map slice of the cache, `fetchEntries` and the functions for
  errors. The simple program for the coins adds models of the maps, the slice,
  the messages and the lookup to the library of the simple program.

  Checked claims:
  * `coinProgram_runtime`: it meets all contracts of `CoinRuntime`.
  * `exists_coinLibraries`: one program meets these contracts, the contracts for
    the maps of ids and positions, for the map slice and for `fetchEntries`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- `mapaccess1`: the maps of coins, or the maps of the block index. -/
noncomputable def coinFind (s : State) : State :=
  if s.regs 10 = coinMapType then access_ 36 s else findIn s

/-- `mapaccess2`: the maps of coins, the maps of positions, or the sets. -/
noncomputable def coinHas (s : State) : State :=
  if s.regs 10 = coinMapType then access_ 36 s
  else if s.regs 10 = placeMapType then access_ 32 s else findKey s

/-- `mapassign`: the maps of coins, the maps of positions, or the earlier ones. -/
noncomputable def coinAssign (s : State) : State :=
  if s.regs 10 = coinMapType then assignKey 36 s
  else if s.regs 10 = placeMapType then assignKey 32 s else assign s

/-- The functions that the program for the coins adds. -/
noncomputable def coinTable : List (Word × (State → State)) :=
  [(0x1d118#64, coinFind), (0x1d390#64, coinHas), (0x1d610#64, coinAssign),
    (btcdRV64CacheGetBase, sliceGet), (0x2ef468#64, slicePut),
    (btcdRV64CacheDeleteBase, sliceDelete), (0x7a100#64, boxString), (0x2efc10#64, fetchEmpty)]

/-- The program for the coins. -/
noncomputable def coinProgram : Program :=
  program fun pc => ((coinTable ++ table).lookup pc).getD id

private theorem coin_maps : CoinMapLibrary coinProgram coinMaps :=
  coinMapLibrary (fun _ type => ite_eq_left type) (fun _ type => ite_eq_left type)
    (fun _ type => ite_eq_left type) rfl

/-- The program for the coins meets the contracts of the functions that the coin functions
call. -/
theorem coinProgram_runtime : CoinRuntime coinProgram coinMaps where
  rt := runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  tokens := tokenLibrary rfl rfl
  blocks := blockLibrary rfl rfl
  msg := messageLibrary rfl rfl rfl
  hashes := hashLibrary rfl
  maps := coin_maps
  errors := errorLibrary rfl rfl

/-- One program meets all contracts that the coin functions assume. -/
theorem exists_coinLibraries :
    ∃ (G : Program) (V W : CoinMapView) (P : PlaceView),
      CoinRuntime G V ∧ PlaceLibrary G P ∧ MapSliceLibrary G W 0x1000 ∧
        FetchLibrary G W 0x1000 (fun _ => none) (fun _ => 64) := by
  refine ⟨coinProgram, coinMaps, sliceMap, placeMaps, coinProgram_runtime,
    placeLibrary (fun s type => ?_) fun s type => ?_, mapSliceLibrary rfl rfl rfl,
    fetchLibrary rfl _⟩
  · exact (show coinHas s = access_ 32 s by
      rw [coinHas, type, ite_eq_right (by decide), ite_eq_left rfl])
  · exact (show coinAssign s = assignKey 32 s by
      rw [coinAssign, type, ite_eq_right (by decide), ite_eq_left rfl])

end BtcLean.Impl.ISA.RV64.Chain.Model
