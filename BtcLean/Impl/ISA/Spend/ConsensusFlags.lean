import BtcLean.Script.Interpreter.VerifyFlags

/-!
  # Consensus flag words at the two public interfaces

  The two Linux ABIs use 32-bit words but the bit assignments
  differ between clients. The Go order comes from txscript/engine.go
  at 4024e569. Core follows the VerifyFlag table for v28.0.

  Checked claims:
  * Both words select the same seven flags and clear every other bit.
  * Decoding the Core word recovers the independent consensus record.
  * The witness rule requires P2SH for a valid combination.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The btcd ScriptFlags argument places the seven consensus switches
at bits 0, 6, 1, 3, 4, 12 and 16 in the order of Script.Flags. -/
def btcdFlagWord (f : Flags) : BitVec 32 :=
  BitVec.ofNat 32 (VerifyFlags.ofBits [f.p2sh, f.nullDummy, false, f.checkLockTimeVerify,
    f.checkSequenceVerify, false, f.derSig, false, false, false, false, false,
    f.witness, false, false, false, f.taproot])

/-- Core receives the 32-bit VerifyScript argument for the same seven
consensus flags, with its separate policy flags all clear. -/
def coreFlagWord (f : Flags) : BitVec 32 :=
  BitVec.ofNat 32 (VerifyFlags.ofConsensus f).toWord

/-- Core's 32-bit argument recovers the original consensus flags
and contains no policy flag. -/
theorem coreFlagWord_read (f : Flags) :
    VerifyFlags.ofWord (coreFlagWord f).toNat = VerifyFlags.ofConsensus f := by
  have small : (VerifyFlags.ofConsensus f).toWord < 2 ^ 32 :=
    (VerifyFlags.ofConsensus f).toWord_lt.trans (by decide)
  rw [coreFlagWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, VerifyFlags.ofWord_toWord]

/-- Each argument bit selected by btcd has the original value.
Every bit outside the seven consensus masks is zero. -/
theorem btcdFlagWord_masks (f : Flags) :
    let w := btcdFlagWord f
    w &&& 1 = (if f.p2sh then 1 else 0) ∧
    w &&& 64 = (if f.derSig then 64 else 0) ∧
    w &&& 2 = (if f.nullDummy then 2 else 0) ∧
    w &&& 8 = (if f.checkLockTimeVerify then 8 else 0) ∧
    w &&& 16 = (if f.checkSequenceVerify then 16 else 0) ∧
    w &&& 4096 = (if f.witness then 4096 else 0) ∧
    w &&& 65536 = (if f.taproot then 65536 else 0) ∧
    w &&& ~~~0x1105b = 0 := by
  cases f
  decide +revert +kernel

/-- Each argument bit selected by Core has the original value.
Every bit outside the seven consensus masks is zero. -/
theorem coreFlagWord_masks (f : Flags) :
    let w := coreFlagWord f
    w &&& 1 = (if f.p2sh then 1 else 0) ∧
    w &&& 4 = (if f.derSig then 4 else 0) ∧
    w &&& 16 = (if f.nullDummy then 16 else 0) ∧
    w &&& 512 = (if f.checkLockTimeVerify then 512 else 0) ∧
    w &&& 1024 = (if f.checkSequenceVerify then 1024 else 0) ∧
    w &&& 2048 = (if f.witness then 2048 else 0) ∧
    w &&& 131072 = (if f.taproot then 131072 else 0) ∧
    w &&& ~~~0x20e15 = 0 := by
  cases f
  decide +revert +kernel

/-- With policy disabled the only entry constraint on the flag
record is that witness enforcement also enables P2SH. -/
theorem valid_coreFlagWord (f : Flags) :
    (VerifyFlags.ofWord (coreFlagWord f).toNat).ValidCombination ↔
      (f.witness = true → f.p2sh = true) := by
  rw [coreFlagWord_read]
  simp [VerifyFlags.ValidCombination, VerifyFlags.ofConsensus, PolicyFlags.none]

/-- The all-clear and all-enabled inputs have distinct encodings
across clients only in the all-enabled case. -/
theorem consensus_flag_examples :
    btcdFlagWord .none = 0 ∧ coreFlagWord .none = 0 ∧
    btcdFlagWord .all = 0x1105b ∧ coreFlagWord .all = 0x20e15 := by
  decide +kernel

end BtcLean.Impl.ISA.Spend
