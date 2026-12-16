import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputLive

/-!
  # The RV64 output count at the CompactSize entry

  Derive all arguments from the same transaction image that
  supplied the completed input stream. The call preserves both
  the old receiver bytes and the original output vector.

  Checked claims:
  * The loaded guard, count, link and receiver satisfy the helper.
  * The helper return establishes the exact zero-output prefix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}
variable {size : hash.length = 20}


/-- The count write starts immediately after the last input and
uses the original receiver, output count and return link. -/
theorem InputCursor.outputSite (h : InputCursor entry tx.body i tx.body.inputs.val.length
    (inputBytes tx.body i tx.body.inputs.val.length hash signature size) s)
    (pc : s.pc = coreRV64SignatureHashBase + 690)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input) :
    ∃ t, CheckedTrace permissions s t ∧
      OutputLive entry tx.body (inputBytes tx.body i tx.body.inputs.val.length hash signature size)
        t ∧ CompactEntry (inputBytes tx.body i tx.body.inputs.val.length hash signature size)
          tx.body.outputs.val.length (coreRV64SignatureHashBase + 1126) t := by
  let supplied := caller tx i coin
  have current := h.writes.image image
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  have view := (Core.Legacy.fields limits selected (current.keepsCaller size)).2.toHeaderAt
  obtain ⟨top, gp, tp, _, _, _, _, ctx, txreg, _⟩ := h.regs
  obtain ⟨t, run, atEntry, link, ptr, n, count, same, mem⟩ :=
    outputCountCall mapped ex top ctx txreg h.slots.1 view limits (current.inverseFive size)
  rw [← pc] at run
  have base := (same 2 (by decide)).trans top
  have stream := mem.symm ▸ h.stream
  have bound := inputBytes_fit (i := i) (j := tx.body.inputs.val.length)
    (signature := signature) limits size
  refine ⟨t, run, ⟨⟨base, (same 3 (by decide)).trans gp, (same 4 (by decide)).trans tp⟩,
    ⟨count, (same 20 (by decide)).trans ctx, (same 21 (by decide)).trans txreg⟩,
    by rw [mem]; exact h.slots.1, by rw [mem]; exact h.saved, by rw [mem]; exact h.writes,
    stream⟩, atEntry, base, ⟨link, by exact ⟨by decide, ex.2.field 1126 2 (by decide)⟩⟩,
    ⟨ptr, n⟩, by have := limits.outputs; omega, stream, by omega, ?_⟩
  rw [mem]
  exact h.writes.guard guard

/-- Every count return reaches the output-loop test with its
full count word, even for an empty vector. -/
theorem OutputLive.countReturned (h : OutputLive entry body
    (inputBytes body i body.inputs.val.length hash signature size) s)
    (valid : i < body.inputs.val.length)
    (post : CompactPost s (coreRV64SignatureHashBase + 1126)
      (inputBytes body i body.inputs.val.length hash signature size ++
        CompactSize.encode (UInt64.ofNat body.outputs.val.length)) t) :
    OutputLive entry body (outputBytes body i 0 hash signature size) t := by
  rw [outputBytes_start valid]
  exact h.advance post.kept post.changes post.stream

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
