import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputSelect

/-!
  # The two RV64 output-loop entries

  Original outputs return to the mode test. A substituted row
  can instead return directly to the selected-index test, with
  the previous SINGLE decision already known.

  Checked claims:
  * Both positions carry the same measured strides.
  * Both decisions reach the original or substituted row as required.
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

/-- The output loop either tests the mode, exits, or resumes
an already established SINGLE branch at the index comparison. -/
def OutputSite (body : TxBody) (i j : Nat) (method : UInt8) (s : State) : Prop :=
  OutputAt body i j method s ∨
    (isSingle method.toUInt32 ∧ j < outputCount body i method.toUInt32 ∧
      s.pc = coreRV64SignatureHashBase + 1178 ∧ OutputRegisters j s.regs)

/-- If the effective count is exhausted, control is at lock time. -/
theorem OutputSite.exit (pos : OutputSite body i (outputCount body i method.toUInt32) method s) :
    s.pc = coreRV64SignatureHashBase + 710 := by
  rcases pos with first | direct
  · simpa using first.1
  exact False.elim (Nat.lt_irrefl _ direct.2.1)

/-- The two loop entries reach the same row decision. Only x15
can differ from the original registers. -/
theorem OutputSite.select (pos : OutputSite body i j method s)
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash s.mem)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : s.regs 2 = hashFrame) (selected : s.regs 27 = word i) (bounded : i < 2 ^ 15)
    (active : j < outputCount body i method.toUInt32)
    (mode : readLE s.mem (hashFrame + 8) 8 = word method.toNat &&& 31) :
    let site : Word := if isSingle method.toUInt32 ∧ j < i then 1182 else 1146
    OutputRegisters j s.regs ∧ ∃ v, CheckedTrace permissions s
      ⟨coreRV64SignatureHashBase + site, put s.regs 15 v, s.mem⟩ := by
  intro site
  rcases pos with ⟨pc, slots⟩ | ⟨single, _, pc, slots⟩
  · rw [ite_eq_left active] at pc
    have path := selectOutput mapped ex top selected bounded (slots active) active mode
    rw [← pc] at path
    exact ⟨slots active, _, path⟩
  have path := selectSingle mapped ex selected bounded slots.1.1 active single
  rw [← pc] at path
  have same : put s.regs 15 (s.regs 15) = s.regs := by
    funext j
    by_cases eq : j = 15 <;> simp [put_apply, eq]
  refine ⟨slots, s.regs 15, ?_⟩
  rw [same]
  exact path

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
