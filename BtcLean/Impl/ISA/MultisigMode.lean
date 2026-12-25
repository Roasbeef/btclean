import BtcLean.Impl.ISA.MultisigCall

/-!
  # The mode of the script of one call of btcd's opcodeCheckMultiSig

  The engine holds the witness program at offset 392 and its version at offset
  384. btcd uses the BIP143 signature hash if there is a program of version
  zero.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Memory readLE)

/-- The engine has no witness program for a legacy script, and a program of
version zero otherwise. -/
def Mode (c : Call) (start : Memory) : Prop :=
  match c.witness with
  | false => readLE start (c.vm + 392) 8 = 0
  | true => readLE start (c.vm + 392) 8 ≠ 0 ∧ readLE start (c.vm + 384) 8 = 0

end BtcLean.Impl.ISA.Multisig
