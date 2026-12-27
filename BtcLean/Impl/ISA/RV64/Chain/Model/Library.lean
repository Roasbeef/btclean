import BtcLean.Impl.ISA.RV64.Chain.Model.BigArithmetic
import BtcLean.Impl.ISA.RV64.Chain.Model.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Clock
import BtcLean.Impl.ISA.RV64.Chain.Model.Deployments
import BtcLean.Impl.ISA.RV64.Chain.Model.DigestLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps
import BtcLean.Impl.ISA.RV64.Chain.Model.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Logging
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Model.Saving
import BtcLean.Impl.ISA.RV64.Chain.Model.Sets
import BtcLean.Impl.ISA.RV64.Chain.Model.SliceCopy
import BtcLean.Impl.ISA.RV64.Chain.Model.Sorting
import BtcLean.Impl.ISA.RV64.Chain.Model.TokenLibrary

/-!
  # The simple library

  Each entry of the table gives the function at one address of the binary. A
  new contract needs a new entry here and a proof that the function meets it.

  Checked claims:
  * `exists_library`: one program meets the contracts of the runtime, of
    `math/big`, of the hash functions, of the small functions, of the sets,
    of the block index and of the functions that sort at the same time.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- `mapassign` serves the map of the block index and the sets. The type of the map
says which one it is. -/
noncomputable def assign (s : State) : State := if s.regs 10 = nodesType then addIn s else addKey s

/-- The functions of the library. -/
noncomputable def table : List (Word × (State → State)) :=
  [(0x29c90#64, newObject), (0x81b30#64, barrier), (0x81b40#64, barrier), (0x81b60#64, barrier),
    (0x2a2a8#64, silent),
    (0x7e078#64, makeSlice), (0x26b98#64, box), (0x26be8#64, box), (0x26ca8#64, boxWord 4),
    (0x7a0a0#64, boxWord 8), (0x81cd8#64, move), (0xcc9c8#64, print), (0x11bf30#64, setBytes),
    (0x119ce8#64, lsh), (0x116d68#64, cmp), (0x116f30#64, bytes), (0x118240#64, rsh),
    (0x1164c0#64, add), (0x1169e0#64, div), (0x1167e0#64, mul), (0x299510#64, doubleHash),
    (0x2e8a80#64, adjustedTime), (0x12570#64, equal), (0x7c9d8#64, random),
    (0x1d390#64, findKey), (0x1d610#64, assign), (0x7a180#64, boxSlice),
    (0x1754d8#64, sortWords), (0x2bb4a0#64, silent),
    (0x2993a8#64, sliceHash), (0x7e128#64, grow), (0x81b50#64, barrier), (0x67e68#64, print),
    (0x1d118#64, findIn), (0x1ea78#64, markIn), (0x7a688#64, smallMap), (0x2a218#64, startIn),
    (0x2a260#64, nextIn), (0x7aa98#64, copySlice), (0x2bb590#64, silent), (0x345d00#64, nothing),
    (0x13ebd0#64, digest), (0x81b70#64, barrier), (deploymentBase, deployed)]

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
  setLibrary (fun _ _ => rfl) fun _ other => ite_eq_right other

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
