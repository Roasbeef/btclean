import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankCall

/-!
  # The repeated RV64 SINGLE output branch

  The +1214 continuation reads back the inline tag. The writer
  preserved the comparison limit and both cursors. Advancing
  this blank position leaves at least the selected output to write.

  Checked claims:
  * The tag comparison skips the large-script branch.
  * The effective count forces another index test at +1178.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : script.length ≤ 10000}
open BtcLean.Script.Sighash (blankOutput)
variable {P Q : State → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A blank row cannot be the final position. Its checked return
advances both cursors and repeats directly at the index test. -/
theorem Sending.blankBack (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (bounded : i < 2 ^ 15) (active : j < outputCount body i method.toUInt32)
    (earlier : isSingle method.toUInt32 ∧ j < i)
    (pc : s.pc = coreRV64SignatureHashBase + 1214) (regs : OutputRegisters j s.regs)
    (tag : (readLE s.mem (hashFrame + 540) 4).truncate 32 = 0) :
    CheckedArrives permissions s fun t =>
      OutputSite body i (j + 1) method t ∧ Sending entry body i method bytes t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  have chosen := (output_active active).1
  have count : outputCount body i method.toUInt32 = i + 1 := by
    rw [outputCount, ite_eq_right chosen, ite_eq_left earlier.1]
  have more : j + 1 < outputCount body i method.toUInt32 := by
    rw [count]
    exact Nat.succ_lt_succ earlier.2
  obtain ⟨⟨index, offset, sel⟩, obj, limit, neg⟩ := regs
  have inc : ((word j + 1).truncate 32).signExtend 64 = word (j + 1) := by
    rw [show word j + 1 = word (j + 1) from (BitVec.ofNat_add j 1).symm]
    exact Tokenizer.extend_small (by omega)
  have next : word (40 * j) + 40 = word (40 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one, word, word, BitVec.ofNat_add]
    rfl
  have ne : word (i + 1) ≠ word (j + 1) := by
    intro same
    have a : (word (i + 1)).toNat = i + 1 := Nat.mod_eq_of_lt (by omega)
    have b : (word (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
    rw [same, b] at a
    omega
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 1214, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [h.base.1, limit]
  refine ⟨access (by decide), ?_⟩
  rw [tag, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [index, offset, inc, next, h.count chosen, count, ite_eq_left (by simpa using ne)]
  exact ⟨_, .refl, .inr ⟨earlier.1, more, rfl, ⟨rfl, rfl, sel⟩, obj, limit, neg⟩,
    h.base, h.count, h.args, h.mode, h.saved, h.writes, h.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
