import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeIdCall

/-!
  # The effective output number and saved ANYONECANPAY offset

  The isolated call saves the selected offset in the bottom word
  of the frame. SHA scratch lies strictly below that word.

  Checked claims:
  * The four bytes belong to the same source row as the txid.
  * The saved offset survives each response to the isolated request.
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

/-- The output number at the retained source address reaches the
writer. Every isolated return also retains the selected row offset. -/
theorem Cursor.writeIndex (h : Cursor entry tx.body i j method bytes s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : inputSource i j method.toUInt32 < tx.body.inputs.val.length)
    (pc : s.pc = idReturn method) (addr : s.regs 23 = row (inputSource i j method.toUInt32))
    (indirect : anyoneCanPay method.toUInt32 → s.regs 25 = word (104 * i))
    (fits : bytes.length + 4 < 2 ^ 64) :
    let index := Codec.encode tx.body.inputs.val[inputSource i j method.toUInt32].prevout.vout
    WriteThrough bytes index (pointReturn method) s fun out =>
      out.pc = pointReturn method ∧
        (anyoneCanPay method.toUInt32 → readLE out.mem hashFrame 8 = word (104 * i)) ∧
        Cursor entry tx.body i j method (bytes ++ index) out := by
  intro index
  let supplied := caller tx i coin
  have current := h.writes.image image
  have rows := (Core.Legacy.fields limits selected (current.keepsCaller size)).2
  have count : index.length = 4 := rfl
  have bound := lt_of_lt_of_le active limits.inputs
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  obtain ⟨t, path, target, link, ctx, ptr, len, regs, mem⟩ :=
    vout mapped ex h.regs h.slots addr indirect bound
  rw [← pc] at path
  have live : Cursor entry tx.body i j method bytes t := by
    unfold indexMem at mem
    split at mem
    · let mid := { t with
        mem := wordCopy s.mem (row (inputSource i j method.toUInt32) + 32) (hashFrame + 152) }
      have step := h.localStore (t := mid) regs (vout_frame _ _)
      exact step.offsetStore regs _ mem
    exact h.localStore regs (by rw [mem]; exact vout_frame _ _)
  have back : TextAccess permissions (pointReturn method) 2 := by
    unfold pointReturn
    split
    · exact ⟨by decide, ex.2.field 358 2 (by decide)⟩
    exact ⟨by decide, ex.2.field 588 2 (by decide)⟩
  have request : Request bytes index (pointReturn method) t := by
    refine live.request image size target link back ctx ptr ?_ ?_ ?_ ?_
    · rw [len, count]
      rfl
    · rwa [count]
    · rw [count]
      exact ⟨readable (by decide), away (by decide), away (by decide)⟩
    rw [len]
    apply (rows.input _ active).1.vout_copy
    rw [mem, indexMem]
    split
    · rw [store64, DisjointRead.read_store (away (by decide))]
      exact wordCopy_read _ _ _
    exact wordCopy_read _ _ _
  refine ⟨t, path, request, ?_⟩
  intro out reply
  obtain ⟨call, _, after⟩ := live.returned request reply
  refine ⟨call, ?_, after⟩
  intro one
  have change := request.changes (limit := hashFrame) reply (by rw [regs.1])
  rw [change _ _ (away (by decide)) (away (by decide)), mem, indexMem, ite_eq_left one]
  exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
