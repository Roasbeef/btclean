import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputPosition
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputStep

/-!
  # The actual RV64 output-row decision

  The loaded selector distinguishes SINGLE. Only then does
  the original input index decide whether to substitute a blank
  row. The effective count ensures that there is no later row.

  Checked claims:
  * An active row rules out NONE.
  * Exactly the earlier SINGLE rows reach the blank-output block.
  * Both sites preserve the source cursor and original caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : hash.length = 20}
open BtcLean.Script.Sighash (blankOutput)

/-- A nonempty effective vector excludes NONE and its active
SINGLE positions are at or before the original index. -/
theorem output_active (active : j < outputCount body i method.toUInt32) :
    ¬isNone method.toUInt32 ∧ (isSingle method.toUInt32 → j ≤ i) := by
  have step : ¬isNone method.toUInt32 := fun none => by
    rw [outputCount, ite_eq_left none] at active
    omega
  refine ⟨step, fun single => ?_⟩
  rw [outputCount, ite_eq_right step, ite_eq_left single] at active
  exact Nat.le_of_lt_succ active

/-- The checked SINGLE index test can start just after the mode
test or directly after an earlier blank output. -/
theorem selectSingle
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (selected : r 27 = word i) (bounded : i < 2 ^ 15) (index : r 8 = word j)
    (active : j < outputCount body i method.toUInt32) (single : isSingle method.toUInt32) :
    let site : Word := if isSingle method.toUInt32 ∧ j < i then 1182 else 1146
    CheckedTrace permissions ⟨coreRV64SignatureHashBase + 1178, r, m⟩
      ⟨coreRV64SignatureHashBase + site, r, m⟩ := by
  intro site
  suffices CheckedArrives permissions ⟨coreRV64SignatureHashBase + 1178, r, m⟩
      (fun t => t = ⟨coreRV64SignatureHashBase + site, r, m⟩) by
    obtain ⟨_, run, rfl⟩ := this
    exact run
  rv_window mapped ex
  rw [selected, index]
  have le := (output_active active).2 single
  by_cases early : j < i
  · have ne : word i ≠ word j := by
      intro same
      have lhs : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
      have rhs : (word j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [same, rhs] at lhs
      omega
    rw [ite_eq_right (by simpa using ne), show site = 1182 from ite_eq_left ⟨single, early⟩]
    exact ⟨_, .refl, rfl⟩
  have done : site = 1146 := ite_eq_right fun h => early h.2
  rw [show j = i by omega, ite_eq_left (by simp), done]
  exact ⟨_, .refl, rfl⟩

/-- The actual mode and selected index send only earlier SINGLE
positions to the local blank row. Other positions use the original row. -/
theorem selectOutput
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (selected : r 27 = word i) (bounded : i < 2 ^ 15)
    (slots : OutputRegisters j r) (active : j < outputCount body i method.toUInt32)
    (mode : readLE m (hashFrame + 8) 8 = word method.toNat &&& 31) :
    let site : Word := if isSingle method.toUInt32 ∧ j < i then 1182 else 1146
    CheckedTrace permissions ⟨coreRV64SignatureHashBase + 1172, r, m⟩
      ⟨coreRV64SignatureHashBase + site, put r 15 (word method.toNat &&& 31), m⟩ := by
  intro site
  obtain ⟨⟨index, _, sel⟩, _⟩ := slots
  suffices CheckedArrives permissions ⟨coreRV64SignatureHashBase + 1172, r, m⟩
      (fun t => t = ⟨coreRV64SignatureHashBase + site,
        put r 15 (word method.toNat &&& 31), m⟩) by
    obtain ⟨_, run, rfl⟩ := this
    exact run
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [mode, sel]
  by_cases single : isSingle method.toUInt32
  · have eq := (outputTests method).2.mpr single
    rw [eq, ite_eq_right (by decide)]
    exact ⟨_, selectSingle (r := put r 15 3) mapped ex selected bounded index active single, rfl⟩
  have ne := mt (outputTests method).2.mp single
  have done : site = 1146 := ite_eq_right fun h => single h.1
  rw [ite_eq_left (by simpa using ne), done]
  exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
