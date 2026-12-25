import BtcLean.Impl.ISA.MultisigTables
import BtcLean.Impl.ISA.RV64.MultisigTaking

/-!
  # The tables of btcd's RV64 opcodeCheckMultiSig

  The frame of the RV64 opcode has the buffers for short tables at the offsets
  from 520 to 576. The known words end at 648.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)

/-- The key table at `keys`, the signature table at `sigs` and the records
`recs` of the signatures that the opcode has taken. -/
abbrev Tables (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (keys sigs : Word) (recs : List Word) (m : Memory) : Prop :=
  ISA.Multisig.Tables 520 576 72 648 p H I sp depth c flags keys sigs recs m

end BtcLean.Impl.ISA.RV64.Multisig
