import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeRequest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPointPath

/-!
  # Submitting the selected original RV64 transaction ID

  Both return links refer to the measured writer. The continuation
  retains x23 and, for ANYONECANPAY, the original x25 offset.

  Checked claims:
  * Each checked branch streams exactly its original 32-byte txid.
  * Every permitted reply returns to the matching output-number load.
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
variable {tx : Tx} {coin : Coin} {input : TxIn}

/-- The writer cursor obtains the original transaction ID from the
effective source, retaining both addressing registers on return. -/
theorem Cursor.writeId (h : Cursor entry tx.body i j method bytes s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : inputSource i j method.toUInt32 < tx.body.inputs.val.length)
    (pc : s.pc = coreRV64SignatureHashBase + 312) (indirect : Offset method i s.mem)
    (fits : bytes.length + 32 < 2 ^ 64) :
    let id := tx.body.inputs.val[inputSource i j method.toUInt32].prevout.txid.bytes
    WriteThrough bytes id (idReturn method) s fun out =>
      out.pc = idReturn method ∧ out.regs 23 = row (inputSource i j method.toUInt32) ∧
        (anyoneCanPay method.toUInt32 → out.regs 25 = word (104 * i)) ∧
        Cursor entry tx.body i j method (bytes ++ id) out := by
  intro id
  let supplied := caller tx i coin
  have current := h.writes.image image
  have rows := (Core.Legacy.fields limits selected (current.keepsCaller size)).2
  have count : id.length = 32 :=
    tx.body.inputs.val[inputSource i j method.toUInt32].prevout.txid.property
  have bound := lt_of_lt_of_le active limits.inputs
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  obtain ⟨t, path, target, link, ctx, ptr, len, addr, off, regs, mem⟩ :=
    txid mapped ex h.regs h.slots rows.toHeaderAt indirect
  rw [← pc] at path
  have live : Cursor entry tx.body i j method bytes t :=
    ⟨regs, by rw [mem]; exact h.saved, by rw [mem]; exact h.slots,
      by rw [mem]; exact h.writes, by rw [mem]; exact h.stream⟩
  have back : TextAccess permissions (idReturn method) 2 := by
    unfold idReturn
    split
    · exact ⟨by decide, ex.2.field 340 2 (by decide)⟩
    exact ⟨by decide, ex.2.field 572 2 (by decide)⟩
  have request : Request bytes id (idReturn method) t := by
    refine live.request image size target link back ctx ptr ?_ ?_ ?_ ?_
    · rw [len, count]
      rfl
    · rwa [count]
    · rw [count]
      exact (row_access bound).1
    rw [mem, len]
    exact (rows.input _ active).1.txid
  refine ⟨t, path, request, ?_⟩
  intro out reply
  obtain ⟨pc, keep, after⟩ := live.returned request reply
  exact ⟨pc, (keep 23 (by decide)).trans addr, fun one =>
    (keep 25 (by decide)).trans (off one), after⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
