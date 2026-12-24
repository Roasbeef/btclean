import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputTxid

/-!
  # The four-byte previous output index on RV64

  The txid continuation retains x23, so the next word is read
  from the same input even after an arbitrary write response.
  The submitted address is the local copy, not the vector field.

  Checked claims:
  * The local argument is the wire encoding of the original output number.
  * The stream reaches the selected-input test with the whole outpoint.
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

/-- The load at +572 and the second SHA write append the output
number from the very same row used for the preceding txid. -/
theorem InputCursor.writeVout (h : InputCursor entry tx.body i j bytes s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < tx.body.inputs.val.length) (pc : s.pc = coreRV64SignatureHashBase + 572)
    (addr : s.regs 23 = row j) (fits : bytes.length + 4 < 2 ^ 64) :
    let index := Codec.encode tx.body.inputs.val[j].prevout.vout
    WriteThrough bytes index (coreRV64SignatureHashBase + 588) s fun out =>
      out.pc = coreRV64SignatureHashBase + 588 ∧
        InputCursor entry tx.body i j (bytes ++ index) out := by
  intro index
  let supplied := caller tx i coin
  have current := h.writes.image image
  have rows := (Core.Legacy.fields limits selected (current.keepsCaller size)).2
  have count : index.length = 4 := rfl
  have bound := lt_of_lt_of_le active limits.inputs
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  obtain ⟨t, path, target, link, ctx, ptr, len, regs, mem⟩ :=
    voutCall mapped ex h.regs h.slots addr bound
  rw [← pc] at path
  have live := h.localStore regs (by rw [mem]; exact vout_frame _ _)
  have request : Request bytes index (coreRV64SignatureHashBase + 588) t := by
    refine live.request image size target link ⟨by decide, ex.2.field 588 2 (by decide)⟩
      ctx ptr ?_ ?_ ?_ ?_
    · rw [len, count]
      rfl
    · rwa [count]
    · rw [count]
      exact ⟨readable (by decide), away (by decide), away (by decide)⟩
    rw [mem, len]
    exact (rows.input j active).1.vout_copy (wordCopy_read _ _ _)
  refine ⟨t, path, request, ?_⟩
  intro out reply
  obtain ⟨back, _, after⟩ := live.returned request reply
  exact ⟨back, after⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
