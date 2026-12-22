import BtcLean.Impl.ISA.X86.VerifyNullComparePath

/-!
  # A reached comparison for OP_0 and a nonempty public key

  The witness chooses each service's own scratch image without fixing the comparison bit.

  Checked claims:
  * The reached handler preserves the two original slots and computed hash equality.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.EvalImages (coreAMD64EvalScriptBase)

/-- Starting from the supplied image, the same locking call reaches
HASH160, pushes the commitment, compares the operands and releases both.
The comparison reuses its entry scratch and the volatile registers
other than RAX, which carries the service reply. -/
def ReachedNullComparison [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (m : Memory) (sig hash key : List UInt8)
    (s target u : State) : Prop :=
  let array := Core.SequencePool.headers 4
  let fresh := Core.SequencePool.payload 2
  ∃ t dup v back call,
    NullAtHash flags m sig hash key s t dup v ∧
    NullWriter hash key v back call ∧
    ∃ out fin, AfterWrite key call.mem call out ∧ Finalizing key call out fin ∧
    ∃ done ripemd, Finalized key fin.mem call fin done ∧ RipemdAt key call done ripemd ∧
      NullLive hash key array fresh ripemd.mem ∧
    ∃ ready writer, RipemdReady key ripemd ready ∧ RipemdWriting key ripemd ready writer ∧
    ∃ written finish, RipemdWritten key writer.mem ripemd writer written ∧
      RipemdFinishing key ripemd written finish ∧
    ∃ result ended, RipemdFinished key finish.mem ripemd finish result ∧
      NullDigested flags hash key s call result ∧
      NullPublished flags hash key s call result ended ∧
    ∃ checked invoked,
      NullLiteralPath flags hash key s ended checked ∧
      NullCommitment hash key array fresh call result checked ∧
      NullFromLiteral hash key checked target ∧
      AtNullCompare hash key array fresh call result target invoked ∧
      LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      NullOriginal flags key s target.mem ∧
    ∃ ret, CompareReply invoked ret ∧
      let returned := compareReturn invoked ret invoked.mem invoked.regs
      CompareBack array ret target returned ∧ ∃ tested,
        NullCompared hash key array fresh target returned tested ∧
        NullOperands hash key array fresh target tested u ∧
        NullOriginal flags key s u.mem

/-- Every universal comparison continuation holds on a path from the
supplied caller image with the same states. -/
theorem NullThroughCompare.reached [Core.CallerMemory (BitVec 64)]
    {flags : Script.Flags} {m : Memory} {sig hash key : List UInt8}
    {P : State → State → State → Prop}
    (h : NullThroughCompare flags m sig hash key P) :
    ∃ s target u,
      ReachedNullComparison flags m sig hash key s target u ∧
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

/-- The two deletes leave exactly the null signature and the key.
R13B records the hash comparison and OP_CHECKSIG is still pending. -/
theorem existsNullComparison {input : TxIn} {coin : Coin} {right : Script.Token}
    {hash : List UInt8} (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val right)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ s target u, ReachedNullComparison flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash right.data s target u ∧
      u.pc = coreAMD64EvalScriptBase + 17868 ∧
      (u.regs 13).truncate 8 = (if Hash160.hash160 right.data = hash then 1 else 0) ∧
      Core.ScriptRange u.mem (data + 24) (data + 25) [172] ∧
      ItemStack permissions live u.mem VerifyWitness.sp (Core.SequencePool.headers 4) 4
        [(0, []), (keySlot, right.data)] := by
  intro supplied
  apply NullThroughCompare.reached
  apply (compareNullCommitment m empty flags seq pk size).extend
  intro s call result target invoked out u _ released _ prior
  exact ⟨prior.1, prior.2.1, prior.2.2, released.stack⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
