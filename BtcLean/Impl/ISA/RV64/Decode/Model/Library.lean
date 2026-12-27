import BtcLean.Impl.ISA.RV64.Chain.Model.MessageLibrary
import BtcLean.Impl.ISA.RV64.Decode.Model.Pools

/-!
  # The library of the simple program for btcd's block reader

  Checked claims:

  * `reading_runtime`, `reading_messages`, `reading_decode` and `reading_pools`: one program meets
    all contracts that the proofs about the block reader assume.
-/

namespace BtcLean.Impl.ISA.RV64.Decode.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go Chain.Model

/-- The functions of the library. -/
noncomputable def table : List (Word × (State → State)) :=
  [(0x29c90#64, newObject), (0x81b30#64, barrier), (0x81b40#64, barrier), (0x81b50#64, barrier),
    (0x81b60#64, barrier), (0x81b70#64, barrier), (0x2a2a8#64, silent), (0x7e078#64, makeSlice),
    (0x26b98#64, box), (0x26be8#64, box), (0x26ca8#64, boxWord 4), (0x7a0a0#64, boxWord 8),
    (0x81cd8#64, move), (0xcc9c8#64, print), (0x299510#64, doubleHash), (0x2993a8#64, sliceHash),
    (0x7e128#64, grow), (0x7a100#64, boxString), (0x23230#64, decline), (0x23268#64, decline),
    (0x8a768#64, silent), (0x8a7f8#64, fetch)]

/-- The program with this library. -/
noncomputable def reading : Program := program fun pc => (table.lookup pc).getD id

/-- It meets the contracts of the runtime. -/
theorem reading_runtime : Runtime reading :=
  runtime rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- It meets the contracts for hashes and growing slices. -/
theorem reading_messages : MessageLibrary reading := messageLibrary rfl rfl rfl

/-- It meets the contracts for messages about errors. -/
theorem reading_decode : DecodeLibrary reading := decodeLibrary rfl rfl

/-- It meets the contracts of the pools. -/
theorem reading_pools : ScriptPools reading poolAt := scriptPools rfl rfl rfl rfl

end BtcLean.Impl.ISA.RV64.Decode.Model
