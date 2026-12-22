import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupComparePath

/-!
  # One flagged P2PKH execution through the comparison

  The continuation in `ThroughCompare` can omit the path that produced
  its arguments. We keep that path by choosing each hash service's own
  entry memory for scratch and a reply for the reached comparison.

  Checked claims:
  * The loaded caller and all four hash responses lead to the literal push.
  * The comparison, test and two releases produce the continuation's states.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.EvalImages (coreAMD64EvalScriptBase)

/-- Starting from the supplied image, the same locking call reaches
HASH160, pushes the commitment, compares the operands and releases both.
The comparison reuses its entry scratch and the volatile registers
other than RAX, which carries the service reply. -/
def ReachedComparison [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (m : Memory) (sig hash signature key : List UInt8)
    (ptr address : Word) (s target u : State) : Prop :=
  let array := Core.SequencePool.headers 4
  let fresh := Core.SequencePool.payload 2
  ∃ t dup v back call,
    AtHash flags m sig hash signature key ptr address s t dup v ∧
    Writer hash signature key ptr address v back call ∧
    ∃ out fin, AfterWrite key call.mem call out ∧ Finalizing key call out fin ∧
    ∃ done ripemd, Finalized key fin.mem call fin done ∧ RipemdAt key call done ripemd ∧
      RipemdLive hash signature key array ptr address fresh ripemd.mem ∧
    ∃ ready writer, RipemdReady key ripemd ready ∧ RipemdWriting key ripemd ready writer ∧
    ∃ written finish, RipemdWritten key writer.mem ripemd writer written ∧
      RipemdFinishing key ripemd written finish ∧
    ∃ result ended, RipemdFinished key finish.mem ripemd finish result ∧
      Digested flags hash signature key ptr address s call result ∧
      Published flags hash signature key ptr address s call result ended ∧
    ∃ checked invoked,
      LiteralPath flags hash signature key ptr address s ended checked ∧
      PushedCommitment hash signature key ptr address array fresh call result checked ∧
      FromLiteral hash signature key ptr address checked target ∧
      AtCompare hash signature key ptr address array fresh call result target invoked ∧
      LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      Original flags signature key s target.mem ∧
    ∃ ret, CompareReply invoked ret ∧
      let returned := compareReturn invoked ret invoked.mem invoked.regs
      CompareBack array ret target returned ∧ ∃ tested,
        Compared hash signature key ptr address array fresh target returned tested ∧
        ReleasedOperands hash signature key ptr address array fresh target tested u ∧
        Original flags signature key s u.mem

/-- Every universal comparison continuation holds on a path from the
supplied caller image with the very same pointers and states. -/
theorem ThroughCompare.reached [Core.CallerMemory (BitVec 64)]
    {flags : Script.Flags} {m : Memory} {sig hash signature key : List UInt8}
    {P : Word → Word → State → State → State → Prop}
    (h : ThroughCompare flags m sig hash signature key P) :
    ∃ ptr address s target u,
      ReachedComparison flags m sig hash signature key ptr address s target u ∧
      P ptr address s target u := by
  obtain ⟨ptr, address, s, t, dup, v, back, call, entry, send, write⟩ := h
  obtain ⟨out, fin, sent, finalizing, finish⟩ := write call.mem
  obtain ⟨done, ripemd, sha, ripe, liveAt, ready, writer, init, writing, writeRipe⟩ :=
    finish fin.mem
  obtain ⟨written, last, wrote, finishing, finishRipe⟩ := writeRipe writer.mem
  obtain ⟨result, ended, digest, stored, published, checked, target, invoked, path, pushed,
    route, site, library, original, choose⟩ := finishRipe last.mem
  obtain ⟨ret, reply⟩ := site.possible
  obtain ⟨abi, tested, u, compared, released, kept, more⟩ :=
    choose ret reply invoked.mem invoked.regs
  refine ⟨ptr, address, s, target, u, ?_, more⟩
  exact ⟨t, dup, v, back, call, entry, send, out, fin, sent, finalizing,
    done, ripemd, sha, ripe, liveAt, ready, writer, init, writing,
    written, last, wrote, finishing, result, ended, digest, stored, published,
    checked, invoked, path, pushed, route, site, library, original,
    ret, reply, abi, tested, compared, released, kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
