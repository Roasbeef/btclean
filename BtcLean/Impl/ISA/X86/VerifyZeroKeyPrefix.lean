import BtcLean.Impl.ISA.X86.VerifyZeroKeyComparePath

/-!
  # A reached comparison for the signature and an empty public key

  The witness chooses each service's own scratch image without fixing the comparison bit.

  Checked claims:
  * The reached handler preserves the two original slots and computed hash equality.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.EvalImages (coreAMD64EvalScriptBase)
open Eval.Payload.Initial (zeroKeyItems)

/-- Starting from the supplied image, the same locking call reaches
HASH160, pushes the commitment, compares the operands and releases both.
The comparison reuses its entry scratch and the volatile registers
other than RAX, which carries the service reply. -/
def ReachedZeroKeyComparison [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (m : Memory) (sig hash signature : List UInt8)
    (s target u : State) : Prop :=
  let array := Core.SequencePool.headers 4
  let fresh := Core.SequencePool.payload 2
  ∃ t dup v back call,
    ZeroKeyAtHash flags m sig hash signature s t dup v ∧
    ZeroKeyWriter hash signature v back call ∧
    ∃ out fin, AfterWrite [] call.mem call out ∧ Finalizing [] call out fin ∧
    ∃ done ripemd, Finalized [] fin.mem call fin done ∧ RipemdAt [] call done ripemd ∧
      ZeroKeyLive hash signature array ripemd.mem ∧
    ∃ ready writer, RipemdReady [] ripemd ready ∧ RipemdWriting [] ripemd ready writer ∧
    ∃ written finish, RipemdWritten [] writer.mem ripemd writer written ∧
      RipemdFinishing [] ripemd written finish ∧
    ∃ result ended, RipemdFinished [] finish.mem ripemd finish result ∧
      ZeroKeyDigested flags hash signature s call result ∧
      ZeroKeyPublished flags hash signature s call result ended ∧
    ∃ checked invoked,
      ZeroKeyLiteralPath flags hash signature s ended checked ∧
      ZeroKeyCommitment hash signature array fresh call result checked ∧
      ZeroKeyFromLiteral hash signature checked target ∧
      AtZeroKeyCompare hash signature array fresh call result target invoked ∧
      LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      ZeroKeyOriginal flags signature s target.mem ∧
    ∃ ret, CompareReply invoked ret ∧
      let returned := compareReturn invoked ret invoked.mem invoked.regs
      CompareBack array ret target returned ∧ ∃ tested,
        ZeroKeyCompared hash signature array fresh target returned tested ∧
        ZeroKeyOperands hash signature array fresh target tested u ∧
        ZeroKeyOriginal flags signature s u.mem

/-- Every universal comparison continuation holds on a path from the
supplied caller image with the same states. -/
theorem ZeroKeyThroughCompare.reached [Core.CallerMemory (BitVec 64)]
    {flags : Script.Flags} {m : Memory} {sig hash signature : List UInt8}
    {P : State → State → State → Prop}
    (h : ZeroKeyThroughCompare flags m sig hash signature P) :
    ∃ s target u,
      ReachedZeroKeyComparison flags m sig hash signature s target u ∧
      P s target u := by
  obtain ⟨s, t, dup, v, back, call, entry, send, write⟩ := h
  obtain ⟨out, fin, sent, finalizing, finish⟩ := write call.mem
  obtain ⟨done, ripemd, sha, ripe, liveAt, ready, writer, init, writing, writeRipe⟩ :=
    finish fin.mem
  obtain ⟨written, last, wrote, finishing, finishRipe⟩ := writeRipe writer.mem
  obtain ⟨result, ended, digest, stored, published, checked, target, invoked, path, pushed,
    route, site, library, original, choose⟩ := finishRipe last.mem
  obtain ⟨ret, reply⟩ := site.possible
  obtain ⟨abi, tested, u, compared, released, kept, more⟩ :=
    choose ret reply invoked.mem invoked.regs
  refine ⟨s, target, u, ?_, more⟩
  exact ⟨t, dup, v, back, call, entry, send, out, fin, sent, finalizing,
    done, ripemd, sha, ripe, liveAt, ready, writer, init, writing,
    written, last, wrote, finishing, result, ended, digest, stored, published,
    checked, invoked, path, pushed, route, site, library, original,
    ret, reply, abi, tested, compared, released, kept⟩

/-- The two deletes leave exactly the signature and the empty key. R13B
records the hash comparison and OP_CHECKSIG is still pending. -/
theorem existsZeroKeyComparison {input : TxIn} {coin : Coin} {token : Script.Token}
    {hash : List UInt8} (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ s target u, ReachedZeroKeyComparison flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data s target u ∧
      u.pc = coreAMD64EvalScriptBase + 17868 ∧
      (u.regs 13).truncate 8 = (if Hash160.hash160 [] = hash then 1 else 0) ∧
      Core.ScriptRange u.mem (data + 24) (data + 25) [172] ∧
      ItemStack permissions live u.mem VerifyWitness.sp (Core.SequencePool.headers 4) 4
        (zeroKeyItems token.data) := by
  intro supplied
  apply ZeroKeyThroughCompare.reached
  apply (compareZeroKeyCommitment m empty flags seq pk size).extend
  intro s call result target invoked out u _ released _ prior
  exact ⟨prior.1, prior.2.1, prior.2.2, released.stack⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
