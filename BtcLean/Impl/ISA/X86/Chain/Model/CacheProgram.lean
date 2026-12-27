import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Model.CoinServices
import BtcLean.Impl.ISA.X86.Chain.Model.Library

/-!
  # One program for the coins on x86-64

  The coin functions call the runtime, the script tokenizer, the hash functions,
  the maps and the map slice of the cache, `fetchEntries` and the functions for
  errors. The simple program for the coins adds models of the maps, the slice,
  the messages and the lookup to the library of the simple program.

  Checked claims:
  * `cacheProgram_runtime`: it meets all contracts of `CoinRuntime`.
  * `exists_cacheLibraries`: one program meets these contracts, the contracts for
    the maps of positions, for the map slice and for both uses of `fetchEntries`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (CacheView CoinMapView PlaceView)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- `mapaccess1`: the maps of coins, or the map of the block index. -/
noncomputable def cacheFind (s : State) : State :=
  if s.regs 0 = coinMapType then keyFind 36 s else findIn s

/-- `mapaccess2`: the maps of coins, the maps of positions, or the sets. -/
noncomputable def cacheHas (s : State) : State :=
  if s.regs 0 = coinMapType then keyFind 36 s
  else if s.regs 0 = placeMapType then keyFind 32 s else findKey s

/-- `mapassign`: the maps of coins, the maps of positions, or the earlier ones. -/
noncomputable def cacheAssign (s : State) : State :=
  if s.regs 0 = coinMapType then keyAssign 36 s
  else if s.regs 0 = placeMapType then keyAssign 32 s else assign s

/-- The functions that the program for the coins adds or changes. -/
noncomputable def cacheTable : List (Word × (State → State)) :=
  [(0x410b20#64, cacheFind), (0x410de0#64, cacheHas), (0x4110e0#64, cacheAssign),
    (btcdAMD64CacheGetBase, sliceGet), (0x7bc600#64, slicePut),
    (btcdAMD64CacheDeleteBase, sliceDelete), (0x485ea0#64, boxString), (0x7bcf40#64, fetchEmpty),
    (0x486620#64, keyDelete 36)]

/-- The program for the coins. -/
noncomputable def cacheProgram : Program :=
  program fun pc => ((cacheTable ++ table).lookup pc).getD id

private theorem cache_maps : CoinMapLibrary cacheProgram coinMaps :=
  coinMapLibrary (fun _ type => ite_eq_left type) (fun _ type => ite_eq_left type)
    (fun _ type => ite_eq_left type) rfl

/-- The program for the coins meets the contracts of the functions that the coin functions
call. -/
theorem cacheProgram_runtime : CoinRuntime cacheProgram coinMaps where
  rt := runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  tokens := tokenLibrary rfl
  blocks := blockLibrary rfl rfl
  msg := messageLibrary rfl rfl rfl
  hashes := hashLibrary rfl
  maps := cache_maps
  errors := errorLibrary rfl rfl

/-- One program meets all contracts that the coin functions assume. -/
theorem exists_cacheLibraries :
    ∃ (G : Program) (V W : CoinMapView) (P : PlaceView) (C : CacheView),
      CoinRuntime G V ∧ PlaceLibrary G P ∧ MapSliceLibrary G W 0x1000 ∧
        FetchLibrary G W 0x1000 (fun _ => none) (fun _ => 64) ∧ CacheLibrary G C ∧
          CoinMapDelete G V := by
  refine ⟨cacheProgram, coinMaps, coinMaps, placeMaps, emptyCache, cacheProgram_runtime,
    placeLibrary (fun s type => ?_) fun s type => ?_, mapSliceLibrary rfl rfl rfl,
    fetchLibrary rfl _, cacheLibrary rfl, coinMapDelete fun _ _ => rfl⟩
  · exact (show cacheHas s = keyFind 32 s by
      rw [cacheHas, type, ite_eq_right (by decide), ite_eq_left rfl])
  · exact (show cacheAssign s = keyAssign 32 s by
      rw [cacheAssign, type, ite_eq_right (by decide), ite_eq_left rfl])

end BtcLean.Impl.ISA.X86.Chain.Model
