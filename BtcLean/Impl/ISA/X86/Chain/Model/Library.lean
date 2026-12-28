import BtcLean.Impl.ISA.X86.Chain.Model.BigArithmetic
import BtcLean.Impl.ISA.X86.Chain.Model.BlockLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Clock
import BtcLean.Impl.ISA.X86.Chain.Model.Deployments
import BtcLean.Impl.ISA.X86.Chain.Model.DigestLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.IndexMaps
import BtcLean.Impl.ISA.X86.Chain.Model.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Sets
import BtcLean.Impl.ISA.X86.Chain.Model.SliceCopy
import BtcLean.Impl.ISA.X86.Chain.Model.Sorting
import BtcLean.Impl.ISA.X86.Chain.Model.StateMaps
import BtcLean.Impl.ISA.X86.Chain.Model.TokenLibrary

/-!
  # The simple library on x86-64

  Each entry of the table gives the function at one address of the binary. A
  new contract needs a new entry here and a proof that the function meets it.

  Checked claims:
  * `exists_library`: one program meets the contracts of the runtime, of
    `math/big`, of the hash functions, of the small functions, of the sets, of the
    block index, of the script tokenizer, of the functions that sort at the same time
    and of the maps with soft fork states.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView SetView StateView)
open Go Wide

/-- `mapassign` serves the map of the block index, the maps with states and the sets. The
type of the map says which one it is. -/
noncomputable def assign (s : State) : State :=
  if s.regs 0 = nodesType then addIn s else
    if s.regs 0 = statesType then addState s else addKey s

/-- `mapaccess2` serves the maps with states and the sets. -/
noncomputable def access2 (s : State) : State :=
  if s.regs 0 = statesType then findState s else findKey s

/-- The functions of the library. -/
noncomputable def table : List (Word × (State → State)) :=
  [(0x421fa0#64, newObject), (0x4905a0#64, barrier), (0x4905c0#64, barrier),
    (0x4905e0#64, barrier), (0x490600#64, barrier), (0x490620#64, barrier),
    (0x422780#64, silent), (0x48b180#64, makeSlice), (0x41e180#64, box), (0x41e200#64, box),
    (0x41e300#64, boxWord 4), (0x4861e0#64, boxWord 8), (0x490d00#64, move),
    (0x4f2aa0#64, print), (0x556380#64, setBytes), (0x552500#64, lsh), (0x54dcc0#64, cmp),
    (0x54df00#64, bytes), (0x54fd80#64, rsh), (0x54d020#64, add), (0x54d6a0#64, div),
    (0x54d3e0#64, mul), (0x753d60#64, doubleHash), (0x7b91a0#64, adjustedTime),
    (0x4037a0#64, equal), (0x489700#64, random), (0x486300#64, boxSlice),
    (0x5d96a0#64, sortWords), (0x780480#64, silent), (0x7805c0#64, silent),
    (0x410e80#64, findIn), (0x411440#64, assign), (0x412a00#64, markIn), (0x486940#64, smallMap),
    (0x422680#64, startIn), (0x4226e0#64, nextIn), (0x486f40#64, copySlice),
    (0x835540#64, nothing), (0x411140#64, access2), (0x46df80#64, print),
    (0x753ca0#64, sliceHash), (0x48b260#64, grow), (0x5876e0#64, digest),
    (deploymentBase, deployed)]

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

/-- It has a clock for each time. -/
theorem simple_clock (p : Word) : Clock simple p (· = p.toNat % 2 ^ 40) := clock rfl p

/-- It meets the contracts of the small functions. -/
theorem simple_blockLibrary : BlockLibrary simple := blockLibrary rfl rfl

/-- It meets the contracts for the block index. -/
theorem simple_indexLibrary : IndexLibrary simple indexMaps :=
  indexLibrary rfl (fun _ type => ite_eq_left type) rfl rfl rfl rfl

/-- No set has the type of the maps with states or of the map of the block index. -/
private theorem set_other {s : State} (set_ : ∃ k g, (s.regs 0, k, g) ∈ setTypes) :
    s.regs 0 ≠ nodesType ∧ s.regs 0 ≠ statesType := by
  obtain ⟨k, g, type⟩ := set_
  refine ⟨setType_ne type, fun same => ?_⟩
  rw [same] at type
  rcases type with _ | ⟨_, _ | ⟨_, type⟩⟩
  cases type

/-- It meets the contracts for sets. -/
theorem simple_setLibrary : SetLibrary simple sets :=
  setLibrary (fun _ set_ => ite_eq_right (set_other set_).2) fun _ set_ =>
    (ite_eq_right (set_other set_).1).trans (ite_eq_right (set_other set_).2)

/-- It meets the contracts for the maps with states. -/
theorem simple_stateLibrary : StateLibrary simple stateMaps :=
  stateLibrary (fun _ type => ite_eq_left type) fun s type => by
    have other : s.regs 0 ≠ nodesType := by
      rw [type]
      decide
    exact (ite_eq_right other).trans (ite_eq_left type)

/-- It meets the contracts that the merkle root needs. -/
theorem simple_messageLibrary : MessageLibrary simple := messageLibrary rfl rfl rfl

/-- It meets the contract of the single hash. -/
theorem simple_digestLibrary : DigestLibrary simple := digestLibrary rfl

/-- It meets the contract that the script tokenizer needs. -/
theorem simple_tokenLibrary : TokenLibrary simple := tokenLibrary rfl

/-- It meets the contract of `deploymentState` for each deployment whose rules hold. -/
theorem simple_deployment {S : Given} {chain node id : Word} {active : Prop} (holds : active) :
    Deployment simple S chain node id active := deployment rfl holds

/-- It copies slices. -/
theorem simple_sliceCopy : SliceCopy simple := sliceCopy rfl

/-- It meets the contracts of the functions that sort. -/
theorem simple_sortLibrary : SortLibrary simple := sortLibrary rfl rfl

/-- One program meets all contracts. -/
theorem exists_library : ∃ (G : Program) (V : IndexView) (W : SetView) (M : StateView),
    Runtime G ∧ BigLibrary G ∧ BigArithmetic G ∧ HashLibrary G ∧ BlockLibrary G ∧
      SortLibrary G ∧ IndexLibrary G V ∧ SliceCopy G ∧ SetLibrary G W ∧ MessageLibrary G ∧
      TokenLibrary G ∧ DigestLibrary G ∧ StateLibrary G M :=
  ⟨simple, indexMaps, sets, stateMaps, simple_runtime, simple_bigLibrary, simple_bigArithmetic,
    simple_hashLibrary, simple_blockLibrary, simple_sortLibrary, simple_indexLibrary,
    simple_sliceCopy, simple_setLibrary, simple_messageLibrary, simple_tokenLibrary,
    simple_digestLibrary, simple_stateLibrary⟩

end BtcLean.Impl.ISA.X86.Chain.Model
