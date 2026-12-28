import BtcLean.Impl.ISA.RV64.Chain.Model.BigArithmetic
import BtcLean.Impl.ISA.RV64.Chain.Model.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Clock
import BtcLean.Impl.ISA.RV64.Chain.Model.Deployments
import BtcLean.Impl.ISA.RV64.Chain.Model.DigestLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps
import BtcLean.Impl.ISA.RV64.Chain.Model.Logging
import BtcLean.Impl.ISA.RV64.Chain.Model.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Model.Saving
import BtcLean.Impl.ISA.RV64.Chain.Model.Sets
import BtcLean.Impl.ISA.RV64.Chain.Model.SliceCopy
import BtcLean.Impl.ISA.RV64.Chain.Model.Sorting
import BtcLean.Impl.ISA.RV64.Chain.Model.StateMaps
import BtcLean.Impl.ISA.RV64.Chain.Model.TokenLibrary

/-!
  # The simple library

  Each entry of the table gives the function at one address of the binary. A
  new contract needs a new entry here and a proof that the function meets it.

  Checked claims:
  * `exists_library`: one program meets the contracts of the runtime, of
    `math/big`, of the hash functions, of the small functions, of the sets,
    of the block index and of the functions that sort at the same time.
  * `simple_stateLibrary` and `simple_bulkBarrier`: it meets the contracts of the maps with
    soft fork states and of the write barrier for a whole object, too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- `mapaccess2` serves the sets and the maps with soft fork states. The type of the map
says which one it is. -/
noncomputable def access2 (s : State) : State :=
  if s.regs 10 = statesType then findState s else findKey s

/-- `mapassign` serves the map of the block index, too. -/
noncomputable def assign (s : State) : State :=
  if s.regs 10 = nodesType then addIn s else
    if s.regs 10 = statesType then addState s else addKey s

/-- The functions of the library. -/
noncomputable def table : List (Word × (State → State)) :=
  [(0x29f40#64, newObject), (0x81e18#64, barrier), (0x81e28#64, barrier), (0x81e48#64, barrier),
    (0x2a590#64, silent),
    (0x7e360#64, makeSlice), (0x26e48#64, box), (0x26e98#64, box), (0x26f58#64, boxWord 4),
    (0x7a388#64, boxWord 8), (0x81fc0#64, move), (0xcccf0#64, print), (0x11b458#64, setBytes),
    (0x119210#64, lsh), (0x116290#64, cmp), (0x116458#64, bytes), (0x117768#64, rsh),
    (0x1159e8#64, add), (0x115f08#64, div), (0x115d08#64, mul), (0x29b8e0#64, doubleHash),
    (0x2ec510#64, adjustedTime), (0x12570#64, equal), (0x7ccc0#64, random),
    (0x1d648#64, access2), (0x1d8c8#64, assign), (0x7a468#64, boxSlice),
    (0x174e08#64, sortWords), (0x2bd950#64, silent),
    (0x29b778#64, sliceHash), (0x7e410#64, grow), (0x81e38#64, barrier), (0x68150#64, print),
    (0x1d3d0#64, findIn), (0x1ed30#64, markIn), (0x7a970#64, smallMap), (0x2a4c8#64, startIn),
    (0x2a510#64, nextIn), (0x7ad80#64, copySlice), (0x2bda40#64, silent), (0x34bfc0#64, nothing),
    (0x13e500#64, digest), (0x81e58#64, barrier), (deploymentBase, deployed),
    (0x2ab58#64, silent), (traceFunction, silent)]

/-- The program with this library. -/
noncomputable def simple : Program := program fun pc => (table.lookup pc).getD id

/-- It meets the contracts of the runtime. -/
theorem simple_runtime : Runtime simple :=
  runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- It meets the contracts of `math/big`. -/
theorem simple_bigLibrary : BigLibrary simple := bigLibrary rfl rfl rfl

/-- It meets the contracts for the arithmetic of big integers. -/
theorem simple_bigArithmetic : BigArithmetic simple := bigArithmetic rfl rfl rfl rfl rfl

/-- It meets the contracts of the hash functions. -/
theorem simple_hashLibrary : HashLibrary simple := hashLibrary rfl

/-- It meets the contracts that the merkle root needs. -/
theorem simple_messageLibrary : MessageLibrary simple := messageLibrary rfl rfl rfl

/-- It has a clock for each time. -/
theorem simple_clock (p : Word) : Clock simple p (· = p.toNat % 2 ^ 40) := clock rfl p

/-- It meets the contracts of the small functions. -/
theorem simple_blockLibrary : BlockLibrary simple := blockLibrary rfl rfl

/-- It meets the contracts for sets. -/
theorem simple_setLibrary : SetLibrary simple sets :=
  setLibrary (fun _ ⟨_, _, type⟩ => ite_eq_right (setType_ne_states type)) fun _ node states =>
    (ite_eq_right node).trans (ite_eq_right states)

/-- It meets the contracts for the maps with soft fork states. -/
theorem simple_stateLibrary : StateLibrary simple states :=
  stateLibrary (fun _ type => ite_eq_left type) fun _ type =>
    (ite_eq_right (type ▸ by decide)).trans (ite_eq_left type)

/-- It meets the contract of the write barrier for a whole object. -/
theorem simple_bulkBarrier : BulkBarrier simple := bulkBarrier rfl

/-- It meets the contracts for the block index. -/
theorem simple_indexLibrary : IndexLibrary simple indexMaps :=
  indexLibrary (fun _ _ => rfl) (fun _ type => ite_eq_left type) rfl rfl rfl rfl

/-- It copies slices. -/
theorem simple_sliceCopy : SliceCopy simple := sliceCopy rfl

/-- It meets the contracts of the functions that sort. -/
theorem simple_sortLibrary : SortLibrary simple := sortLibrary rfl rfl

/-- It meets the contracts that the script tokenizer needs. -/
theorem simple_tokenLibrary : TokenLibrary simple := tokenLibrary rfl rfl

/-- It meets the contract of the single hash. -/
theorem simple_digestLibrary : DigestLibrary simple := digestLibrary rfl

/-- It meets the contract of `deploymentState` for each deployment whose rules hold. -/
theorem simple_deployment {S : Given} {chain node id : Word} {active : Prop} (holds : active) :
    Deployment simple S chain node id active := deployment rfl holds

/-- One program meets all contracts. -/
theorem exists_library : ∃ (G : Program) (V : SetView) (W : IndexView),
    Runtime G ∧ BigLibrary G ∧ BigArithmetic G ∧ HashLibrary G ∧ BlockLibrary G ∧
      SetLibrary G V ∧ SortLibrary G ∧ MessageLibrary G ∧ TokenLibrary G ∧
      DigestLibrary G ∧ IndexLibrary G W ∧ SliceCopy G :=
  ⟨simple, sets, indexMaps, simple_runtime, simple_bigLibrary, simple_bigArithmetic,
    simple_hashLibrary, simple_blockLibrary, simple_setLibrary, simple_sortLibrary,
    simple_messageLibrary, simple_tokenLibrary, simple_digestLibrary, simple_indexLibrary,
    simple_sliceCopy⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
