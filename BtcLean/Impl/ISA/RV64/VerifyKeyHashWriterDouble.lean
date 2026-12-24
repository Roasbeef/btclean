import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDigestThrough

/-!
  # RV64 SignatureHash from the complete message through return

  Both measured hashes start from the same checked caller and
  receiver. Every service reply leads to the next linked site.
  The epilogue consumes the guard and link from the original frame.

  Checked claims:
  * Method-one preimages fit the bit length required for SHA-256.
  * Each linked path returns the double hash in the original result area.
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
variable {bytes script hash : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)


open BtcLean.Serialize

/-- The transaction bound leaves room for both final words and
keeps the complete message's bit length within 64 bits. -/
theorem message_fits {sig : List UInt8} {i : Nat} (limits : Spend.TxLimits body)
    (valid : i < body.inputs.val.length) (size : hash.length = 20) :
    (message body i hash sig).length < 2 ^ 61 := by
  have bound : (outputBytes body i body.outputs.val.length hash sig size).length ≤ 2 ^ 24 :=
    Spend.SerializerOutputs.bound limits size _
  have lock : (Codec.encode body.lockTime).length = 4 := encodeBitVecLE_length _ _
  have method : (Codec.encode (1 : UInt32)).length = 4 := encodeBitVecLE_length _ _
  unfold outputBytes at bound
  rw [message, ← Core.Legacy.outputs_complete (sig := sig) valid size, List.length_append,
    List.length_append, lock, method]
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The cleared result and retained message lead through both
Finalize calls, reset and rehash to the measured checker return. -/
theorem OutputLive.doubleHashAt
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee) (fits : bytes.length < 2 ^ 61)
    (cleared : ∃ t, ClearPath s t ∧ t.pc = coreRV64SignatureHashBase + 758 ∧
      DigestFrame entry t ∧ Core.Sha.Buffered t.mem context bytes)
    (restore : ∀ {u}, DigestFrame entry u → u.pc = coreRV64SignatureHashBase + 788 →
      Core.ScriptRange u.mem hashResult (hashResult + 32) (sha256 (sha256 bytes)) →
      Returns permissions u fun out => MessagePost entry out (Script.Sighash.digest bytes)) :
    DigestThrough entry bytes s (fun _ => True) := by
  obtain ⟨clear, path, start, live, stream⟩ := cleared
  obtain ⟨call, run, frame, first⟩ := live.firstCall image size start stream fits
  refine ⟨clear, path, call, run, first, ?_⟩
  intro response reply
  obtain ⟨site, ready, digest⟩ := first.returned frame reply
  apply (ready.rehash image size guard site digest).extend
  rintro back ⟨link, ctx, reset, prior⟩
  obtain ⟨last, jump, held, second⟩ := reset.lastCall image size link ctx prior
  refine ⟨last, jump, second, ?_⟩
  intro endState finalReply
  obtain ⟨exit, kept, result⟩ := second.returned held finalReply
  obtain ⟨before, out, trace, ret, step, post⟩ := restore kept exit result
  exact ⟨before, out, trace, ret, step, post, trivial⟩

/-- For every supported preimage, all permitted service replies
lead from the first digest setup through the actual double hash
and the checked return to the original signing caller. -/
theorem OutputLive.doubleHash (h : OutputLive entry body bytes s)
    (image : ImageAt hash entry.mem) (size : hash.length = 20)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (args : HashArgs 1 entry.mem entry.regs) (pc : s.pc = coreRV64SignatureHashBase + 740)
    (fits : bytes.length < 2 ^ 61) :
    DigestThrough entry bytes s (fun _ => True) :=
  OutputLive.doubleHashAt image size guard fits (h.clearResult image size pc args.2.2.1)
    (fun kept exit result => kept.finish image size guard args exit result)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
