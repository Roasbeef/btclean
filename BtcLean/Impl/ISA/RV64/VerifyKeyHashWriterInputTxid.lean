import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterWriteThrough

/-!
  # Writing the next previous transaction ID on RV64

  The record is selected by the loop counter, which need not be the
  input currently being signed. The address is held in x23 across
  all permitted SHA replies.

  Checked claims:
  * The first argument slice is exactly the original 32-byte ID.
  * Every admitted return reaches the index load with the same row.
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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

/-- The next record's txid enters the receiver directly from the
selected caller's original transaction vector. -/
theorem InputCursor.writeTxid (h : InputCursor entry tx.body i j bytes s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < tx.body.inputs.val.length) (pc : s.pc = coreRV64SignatureHashBase + 312)
    (fits : bytes.length + 32 < 2 ^ 64) :
    let id := tx.body.inputs.val[j].prevout.txid.bytes
    WriteThrough bytes id (coreRV64SignatureHashBase + 572) s fun out =>
      out.pc = coreRV64SignatureHashBase + 572 ∧ out.regs 23 = row j ∧
        InputCursor entry tx.body i j (bytes ++ id) out := by
  intro id
  let supplied := caller tx i coin
  have current := h.writes.image image
  have rows := (Core.Legacy.fields limits selected (current.keepsCaller size)).2
  have count : id.length = 32 := tx.body.inputs.val[j].prevout.txid.property
  have bound := lt_of_lt_of_le active limits.inputs
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  obtain ⟨t, path, target, link, ctx, ptr, len, addr, regs, mem⟩ :=
    txidCall mapped ex h.regs h.slots rows.toHeaderAt
  rw [← pc] at path
  have live : InputCursor entry tx.body i j bytes t :=
    ⟨regs, by rw [mem]; exact h.saved, by rw [mem]; exact h.slots,
      by rw [mem]; exact h.writes, by rw [mem]; exact h.stream⟩
  have request : Request bytes id (coreRV64SignatureHashBase + 572) t := by
    refine live.request image size target link ⟨by decide, ex.2.field 572 2 (by decide)⟩
      ctx ptr ?_ ?_ ?_ ?_
    · rw [len, count]
      rfl
    · rwa [count]
    · rw [count]
      exact (row_access bound).1
    rw [mem, len]
    exact (rows.input j active).1.txid
  refine ⟨t, path, request, ?_⟩
  intro out reply
  obtain ⟨back, keep, after⟩ := live.returned request reply
  exact ⟨back, (keep 23 (by decide)).trans addr, after⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
