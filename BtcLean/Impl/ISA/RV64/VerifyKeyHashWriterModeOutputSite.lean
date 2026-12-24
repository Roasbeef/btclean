import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputLive

/-!
  # The actual RV64 count request and each response

  The slice endpoints and selector come from the retained caller.
  The two return addresses belong to the same loaded writer.

  Checked claims:
  * The body and earlier cursor supply every CompactSize request field.
  * Every returned count establishes the first output prefix.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {signed : Script} {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin}

/-- The input exit supplies the measured count and caller,
including the NONE path with its own link. -/
theorem Cursor.outputSite (h : Cursor entry tx.body i (inputCount tx.body method.toUInt32)
    method (records tx.body i (inputCount tx.body method.toUInt32) method signed) s)
    (pc : s.pc = coreRV64SignatureHashBase + 690)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : Spend.TxLimits tx.body)
    (small : signed.code.val.length ≤ 10000) (selected : tx.body.inputs.val[i]? = some input)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let before := records tx.body i (inputCount tx.body method.toUInt32)
      method signed
    ∃ t, CheckedTrace permissions s t ∧ Sending entry tx.body i method before t ∧
      CompactEntry before (outputCount tx.body i method.toUInt32) (outputLink method) t := by
  intro before
  let supplied := caller tx i coin
  have current := h.writes.image image
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  have view := (Core.Legacy.fields limits selected (current.keepsCaller size)).2.toHeaderAt
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨top, gp, tp, _, _, _, _, ctx, txreg, _, _, idx⟩ := h.regs
  obtain ⟨t, run, atEntry, link, ptr, n, count, same, mem⟩ :=
    callOutputs mapped ex top ctx txreg idx valid h.slots.1 view limits (current.inverseFive size)
  rw [← pc] at run
  have base := (same 2 (by decide)).trans top
  have stream := mem.symm ▸ h.stream
  have bound : before.length ≤ 2 ^ 29 := Spend.LegacySigning.input_bound limits small _
  have fits := (Core.Legacy.outputCount_valid regular).trans limits.outputs
  refine ⟨t, run, ⟨⟨base, (same 3 (by decide)).trans gp, (same 4 (by decide)).trans tp⟩,
    count, ⟨(same 20 (by decide)).trans ctx, (same 21 (by decide)).trans txreg,
      (same 27 (by decide)).trans idx⟩, by rw [mem]; exact h.slots.1, by rw [mem]; exact h.saved,
    by rw [mem]; exact h.writes, stream⟩, atEntry, base, ⟨link, ?_⟩,
    ⟨ptr, n⟩, by omega, stream, by omega, ?_⟩
  · unfold outputLink
    split
    · exact ⟨by decide, ex.2.field 710 2 (by decide)⟩
    exact ⟨by decide, ex.2.field 1126 2 (by decide)⟩
  rw [mem]
  exact h.writes.guard guard

/-- The returned count advances the original stream under each
of the two actual return links. -/
theorem Sending.countReturned
    (h : Sending entry body i method
      (records body i (inputCount body method.toUInt32) method signed) s)
    (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (post : CompactPost s (outputLink method)
      (records body i (inputCount body method.toUInt32) method signed ++
        CompactSize.encode (UInt64.ofNat (outputCount body i method.toUInt32))) t) :
    Sending entry body i method (outputs body i 0 method signed) t := by
  rw [outputs_start valid regular]
  exact h.advance post.kept post.changes.inputs post.stream

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
