import BtcLean.Impl.ISA.RV64.Chain.Model.Asking
import BtcLean.Impl.ISA.RV64.Chain.Model.CoinProgram
import BtcLean.Impl.ISA.RV64.Chain.Model.Orphans

/-!
  # The simple program with orphans

  The library of this program has the functions of the program with coins, those of the pool with
  one orphan and the lookup that also says whether the key is there. The functions `mapaccess1`
  and `mapaccess2` of the runtime tell the maps apart by their types.

  Checked claims:
  * `processed_box`: this program meets the contracts for a btcutil.Block.
  * `processed_library`: it meets the contracts for the coins, the lookup of a node, the question
    whether the database has a block and the orphans.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- The function at an address. -/
noncomputable def processServe (D : Ledger) (pc : Word) : State → State := fun s =>
  if pc = 0x1d390#64 then
    if s.regs 10 = nodesType then lookIndex s
    else if s.regs 10 = 0x4dbae0#64 then orphanFind s else findKey s
  else if pc = 0x1d118#64 then
    if s.regs 10 = 0x4dbb60#64 then orphanWait s else findIn s
  else if pc = 0x2dbeb8#64 then orphanAdd s
  else coinServe D pc s

variable {D : Ledger} {b : Word}

private theorem find_set (s : State) (type : ∃ k g, (s.regs 10, k, g) ∈ setTypes) :
    processServe D 0x1d390#64 s = findKey s := by
  have two : s.regs 10 = 0x4d8800#64 ∨ s.regs 10 = 0x4dbee0#64 := by
    obtain ⟨k, g, mem⟩ := type
    simp only [setTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨eq, -⟩ | ⟨eq, -⟩
    · exact .inl eq
    · exact .inr eq
  change (if s.regs 10 = nodesType then lookIndex s
    else if s.regs 10 = 0x4dbae0#64 then orphanFind s else findKey s) = findKey s
  rcases two with eq | eq
  all_goals rw [ite_eq_right (by rw [eq]; decide), ite_eq_right (by rw [eq]; decide)]

private theorem find_node (s : State) (type : s.regs 10 = nodesType) :
    processServe D 0x1d118#64 s = findIn s := by
  change (if s.regs 10 = 0x4dbb60#64 then orphanWait s else findIn s) = findIn s
  exact ite_eq_right (by rw [type]; decide)

/-- It meets the contracts for a btcutil.Block. -/
theorem processed_box : BoxLibrary (processServe D) :=
  ⟨runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, bigLibrary rfl rfl rfl,
    bigArithmetic rfl rfl rfl rfl rfl, hashLibrary rfl, messageLibrary rfl rfl rfl,
    digestLibrary rfl, clock rfl, blockLibrary rfl rfl,
    setLibrary find_set fun _ other => ite_eq_right other,
    sortLibrary rfl rfl, tokenLibrary rfl rfl,
    rfl⟩

/-- One program meets the contracts that btcd's ProcessBlock needs for the coins, the index and
the orphans. -/
theorem processed_library :
    IndexLibrary (program (processServe D)) indexMaps ∧
      CoinLibrary (program (processServe D)) indexMaps (ledger D) b ∧
      UndoLibrary (program (processServe D)) indexMaps (ledger D) b 0x345bf0#64 ∧
      SaveLibrary (program (processServe D)) indexMaps (ledger D) b 0x345d00#64 ∧
      IndexLook (program (processServe D)) indexMaps ∧
      StoreAnswers (program (processServe D)) (ledger D) b 0x345bf0#64 ∧
      OrphanLibrary (program (processServe D)) orphanPool b := by
  have index : IndexLibrary (program (processServe D)) indexMaps :=
    indexLibrary find_node (fun _ type => ite_eq_left type) rfl rfl rfl rfl
  refine ⟨index, coinLibrary index rfl rfl rfl rfl, undoLibrary rfl rfl rfl rfl rfl rfl,
    saveLibrary rfl rfl, indexLook fun s type => ?_, storeAnswers rfl,
    orphanLibrary (fun s type => ?_) (fun s type => ?_) rfl⟩
  · change (if s.regs 10 = nodesType then lookIndex s
      else if s.regs 10 = 0x4dbae0#64 then orphanFind s else findKey s) = lookIndex s
    exact ite_eq_left type
  · change (if s.regs 10 = nodesType then lookIndex s
      else if s.regs 10 = 0x4dbae0#64 then orphanFind s else findKey s) = orphanFind s
    rw [ite_eq_right (by rw [type]; decide), ite_eq_left type]
  · change (if s.regs 10 = 0x4dbb60#64 then orphanWait s else findIn s) = orphanWait s
    exact ite_eq_left type

end BtcLean.Impl.ISA.RV64.Chain.Model
