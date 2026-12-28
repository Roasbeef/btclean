import BtcLean.Consensus.Header.Version
import BtcLean.Script.Interpreter.Flags

/-!
  # The rules that btcd's checkConnectBlock applies to a block

  The function checks the scripts only above the last checkpoint. It takes the rules for the scripts
  from the time, the height and the version of the block and from the states of three deployments.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Consensus BtcLean.Script

/-- The block is above the last checkpoint. The function checks its scripts. -/
abbrev AboveCheckpoint (last : Option Nat) (height : Nat) : Prop := ∀ n ∈ last, n < height

/-- The first time at which the rules of BIP16 count, in seconds since 1970. -/
def scriptHashTime : Nat := 1333238400

/-- The rules of BIP16 count for the block. -/
abbrev ScriptHashOn (h : BlockHeader) : Prop := scriptHashTime ≤ h.time.toNat

/-- The rule counts for a block with this version at this height. -/
abbrev RuleCounts (version : Int) (first : Nat) (h : BlockHeader) (height : Nat) : Prop :=
  version ≤ h.signedVersion ∧ first ≤ height

/-- The rules for the scripts of a block. -/
def joinFlags (p2sh der check csv segwit tap : Prop) [Decidable p2sh] [Decidable der]
    [Decidable check] [Decidable csv] [Decidable segwit] [Decidable tap] : Flags where
  p2sh := decide p2sh
  derSig := decide der
  nullDummy := decide segwit
  checkLockTimeVerify := decide check
  checkSequenceVerify := decide csv
  witness := decide segwit
  taproot := decide tap

end BtcLean.Impl.ISA.BlockRules
