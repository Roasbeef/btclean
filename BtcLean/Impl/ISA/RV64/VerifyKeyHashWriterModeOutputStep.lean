import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputBack

/-!
  # The original output under all effective RV64 modes

  The same linked writer handles the true row in all-outputs modes
  and at the selected SINGLE position. Its nested size and optional
  script writes remain in each continuation.

  Checked claims:
  * An original row advances the exact effective stream.
  * The returned index and effective count select the next position.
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

/-- The current effective position and the measured signing
stream share one entry through every output. -/
def AtOutput (entry : State) (body : TxBody) (i j : Nat) (method : UInt8)
    (bytes : List UInt8) (s : State) : Prop :=
  OutputSite body i j method s ∧ Sending entry body i method bytes s

/-- The actual linked output writer sends the original amount
and script at an unsubstituted position and advances both cursors. -/
theorem AtOutput.original
    (h : AtOutput entry tx.body i j method (outputs tx.body i j method hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (active : j < outputCount tx.body i method.toUInt32)
    (original : ¬(isSingle method.toUInt32 ∧ j < i)) :
    let pos := active.trans_le (Core.Legacy.outputCount_valid regular)
    OutputStep (outputs tx.body i j method hash signature size) tx.body.outputs.val[j] s
      (AtOutput entry tx.body i (j + 1) method
        (outputs tx.body i (j + 1) method hash signature size)) := by
  intro pos
  let supplied := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have header := (Core.Legacy.fields limits selected
    ((h.2.writes.image image).keepsCaller size)).2.toHeaderAt
  obtain ⟨call, path, pc, link, ctx, amount, obj, regs, live, mem⟩ :=
    h.2.rowCall image size limits valid regular active original h.1 header
  rw [← mem] at amount
  have bound : (outputs tx.body i j method hash signature size).length ≤ 2 ^ 24 :=
    SerializerOutputs.bound limits size j
  have write := writeOutput (live.writes.image image) size (live.writes.guard guard)
    limits selected pos live.stream bound pc link live.base.1 ctx amount obj
  refine ⟨call, path, write.extend ?_⟩
  intro back post _
  have next := live.advance post.kept post.changes.inputs post.stream
  have cursor : OutputRegisters (j + 1) back.regs := by
    have kept := post.kept
    unfold ParserKept at kept
    simpa (disch := decide) only [OutputRegisters, OutputRegs, kept] using regs
  have bytes_eq :
      outputs tx.body i (j + 1) method hash signature size =
        sizedOutput (outputs tx.body i j method hash signature size) tx.body.outputs.val[j] ++
          tx.body.outputs.val[j].scriptPubKey.code.val := by
    have step := Core.Legacy.output_step regular (LegacyInputs.keyHashScript hash signature size)
      active
    dsimp only at step
    rw [Core.Legacy.output_original _ original] at step
    exact step
  rw [← bytes_eq] at next
  obtain ⟨out, done, pos, current⟩ :=
    next.rowBack image size limits regular (output_active active).1 active post.pc cursor
  exact ⟨out, done, .inl pos, current⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
