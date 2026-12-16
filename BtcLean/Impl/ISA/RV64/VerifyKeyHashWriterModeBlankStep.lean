import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankThrough
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputStep

/-!
  # A complete substituted RV64 output

  The original active cursor selects the local blank. Its all-ones
  amount, zero size, inline branch, guard and restored +1214 link
  feed the next index comparison without another mode test.

  Checked claims:
  * Both writes use the measured local fields.
  * Every return advances the independent output prefix by one blank row.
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

/-- Every earlier SINGLE position writes the blank output and
advances through the inline comparison and actual return link. -/
theorem AtOutput.substitute
    (h : AtOutput entry tx.body i j method (outputs tx.body i j method hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (active : j < outputCount tx.body i method.toUInt32)
    (earlier : isSingle method.toUInt32 ∧ j < i) :
    BlankStep (outputs tx.body i j method hash signature size) s
      (AtOutput entry tx.body i (j + 1) method
        (outputs tx.body i (j + 1) method hash signature size)) := by
  let supplied := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have bounded := valid.trans_le limits.inputs
  obtain ⟨call, path, pc, link, ctx, amount, obj, regs, live, _, tag⟩ :=
    h.2.blankCall image size bounded active earlier h.1
  have loaded := live.writes.image image
  have before := live.writes.guard guard
  have bound : (outputs tx.body i j method hash signature size).length ≤ 2 ^ 24 :=
    SerializerOutputs.bound limits size j
  obtain ⟨write, submit, frame, request⟩ :=
    submitBlank loaded size before pc live.base.1 ctx amount obj live.stream (by omega)
  refine ⟨call, path, write, submit, request, ?_⟩
  intro back reply
  obtain ⟨after, work⟩ := frame.returned request reply
  have width : (Codec.encode blankOutput.value).length = 8 := encodeBitVecLE_length _ _
  obtain ⟨start, run, ready, count⟩ := blankSize work loaded size before after tag
    (by rw [List.length_append, width]; omega)
  refine ⟨start, run, (count.run (ready.changes.writes.image loaded) size).extend ?_⟩
  intro counted post _
  have wrote := ready.advance post.kept post.changes post.stream
  obtain ⟨last, branch, done, site⟩ := blankEmpty wrote loaded size post.pc tag
  obtain ⟨returned, exit, target, kept, changes, stream⟩ :=
    done.finishAt true loaded size before live.base.1 link site
  refine ⟨returned, branch.trans exit, target, ?_⟩
  have current : OutputRegisters j returned.regs := by
    unfold ParserKept at kept
    simpa (disch := decide) only [OutputRegisters, OutputRegs, kept] using regs
  have zero : (readLE returned.mem (hashFrame + 540) 4).truncate 32 = 0 := by
    rw [changes _ _ (away (by decide)) (away (by decide))]
    exact tag
  have next := live.advance kept changes.inputs stream
  have bytes_eq :
      outputs tx.body i (j + 1) method hash signature size =
        outputs tx.body i j method hash signature size ++ Codec.encode blankOutput.value ++
          CompactSize.encode (UInt64.ofNat 0) := by
    have step := Core.Legacy.output_step regular (LegacyInputs.keyHashScript hash signature size)
      active
    dsimp only at step
    rw [Core.Legacy.output_blank _ earlier.1 earlier.2] at step
    rw [outputs, step, show blankOutput.scriptPubKey.code.val = [] from rfl, List.append_nil]
    rfl
  rw [← bytes_eq] at next
  exact next.blankBack image size bounded active earlier target current zero

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
