import BtcLean.Impl.ISA.MultisigScript
import BtcLean.Impl.ISA.RV64.MultisigTables

/-!
  # The script code in btcd's RV64 opcodeCheckMultiSig

  The frame of the RV64 opcode and the known words of its caller have 648
  bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The slice at `src` with capacity `cap` holds the script code. -/
abbrev Scripted (p : Permissions) (H : GoHeap) (sp : Word) (depth : Nat) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (m : Memory) : Prop :=
  ISA.Multisig.Scripted 648 p H sp depth recs src cap code m

end BtcLean.Impl.ISA.RV64.Multisig
