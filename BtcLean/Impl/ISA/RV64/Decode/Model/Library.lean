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
  [(0x29f40#64, newObject), (0x81e18#64, barrier), (0x81e28#64, barrier), (0x81e38#64, barrier),
    (0x81e48#64, barrier), (0x81e58#64, barrier), (0x2a590#64, silent), (0x7e360#64, makeSlice),
    (0x26e48#64, box), (0x26e98#64, box), (0x26f58#64, boxWord 4), (0x7a388#64, boxWord 8),
    (0x81fc0#64, move), (0xcccf0#64, print), (0x29b8e0#64, doubleHash), (0x29b778#64, sliceHash),
    (0x7e410#64, grow), (0x7a3e8#64, boxString), (0x234e0#64, decline), (0x23518#64, decline),
    (0x8aa50#64, silent), (0x8aae0#64, fetch)]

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
