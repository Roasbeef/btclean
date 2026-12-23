import SailVerifyKeyHashMatch
import Lean

/-!
  # Dependencies of the paired RV64 key-hash comparison

  Checked claims:
  * Both digest calls read their measured arguments.
  * All admitted replies feed the actual comparison and both releases.
-/

open Lean BtcLean.Impl.ISA BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck
open BtcLean.Impl.ISA.RV64.VerifySplitFixture

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  for (root, required) in [
      (``CoreKeyHash.loaded, [``KeyHash.HashFrame.byte, ``VerifyWitness.away]),
      (``KeyHash.Hashed.drop, [``KeyHash.Hashed.dropFrom]),
      (``KeyHash.Hashed.allocate, [``KeyHash.Hashed.allocateFrom]),
      (``KeyHash.Hashed.allocateFrom, [``KeyHash.Hashed.dropFrom]),
      (``KeyHash.Allocated.copy, [``KeyHash.Allocated.copyFrom]),
      (``KeyHash.Copied.release, [``KeyHash.Copied.releaseFrom]),
      (``CoreKeyHash.localFrame, [``CoreKeyHash.loaded]),
      (``CoreKeyHash.sha, [``CoreKeyHash.localFrame, ``KeyHash.writeFrame,
        ``CoreSequence.paired, ``CoreSequence.checked]),
      (``CoreKeyHash.ripemd, [``CoreKeyHash.localFrame, ``KeyHash.Finalizing.frames,
        ``CoreSequence.paired, ``CoreSequence.checked, ``ShaReply.reads]),
      (``CoreKeyHash.finalize, [``CoreKeyHash.localFrame, ``KeyHash.ripemdWriteRead,
        ``CoreSequence.paired, ``CoreSequence.checked]),
      (``CoreKeyHash.digest, [``CoreKeyHash.loaded, ``KeyHash.RipemdFinalizing.digest,
        ``KeyHash.RipemdFinalizing.outside, ``ShaReply.reads]),
      (``CoreKeyHash.liftHash, [``CoreKeyHash.liftWrite, ``CoreKeyHash.PairedWrite.payload,
        ``CoreKeyHash.sha, ``CoreKeyHash.ripemd, ``CoreKeyHash.finalize, ``CoreKeyHash.digest]),
      (``CoreKeyHash.replace, [``CoreSequence.bulk, ``CoreSequence.checked,
        ``CoreSequence.release]),
      (``CoreKeyHash.operands, [``CoreKeyHash.replace, ``CoreSequence.checked,
        ``CoreSequence.allocate, ``CoreSequence.spareCopy]),
      (``CoreKeyHash.deleteAt, [``CoreSequence.release]),
      (``CoreKeyHash.compareAt, [``CoreKeyHash.operands, ``CoreSequence.paired,
        ``CoreSequence.checked, ``KeyHash.Active.pair, ``ShaReply.reads]),
      (``CoreKeyHash.remove, [``CoreKeyHash.deleteAt, ``CoreSequence.paired,
        ``CoreSequence.checked]),
      (``CoreKeyHash.liftOperands, [``CoreKeyHash.liftHash, ``CoreKeyHash.ThroughHash.extend,
        ``CoreKeyHash.compareAt, ``CoreKeyHash.remove]),
      (``CoreKeyHash.equality, [``CoreKeyHash.liftOperands, ``KeyHash.afterOperands]),
      (``CoreKeyHash.Observed, [``CoreKeyHash.PairedWrite, ``KeyHash.Finalizing,
        ``KeyHash.RipemdWriting, ``KeyHash.RipemdFinalizing, ``CoreSequence.PairedPath,
        ``KeyHash.PushedCommitment, ``KeyHash.AtCompare, ``Memcmp.Reply, ``KeyHash.Removed]),
      (``CoreKeyHash.Matched, [``CoreKeyHash.Observed, ``Core.Legacy.caller]),
      (``CoreKeyHash.ThroughOperands.witness, [``CoreKeyHash.Observed]),
      (``CoreKeyHash.matched, [``CoreKeyHash.equality, ``CoreKeyHash.ThroughOperands.witness,
        ``Core.Legacy.caller, ``Spend.LegacyHashExample.signedAll])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.matched
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.liftWrite, ``CoreKeyHash.liftHash, ``CoreKeyHash.liftOperands,
      ``CoreKeyHash.enter, ``CoreKeyHash.tailPath, ``CoreKeyHash.digest, ``CoreKeyHash.sha,
      ``CoreKeyHash.ripemd, ``CoreKeyHash.finalize, ``CoreKeyHash.compareAt,
      ``CoreKeyHash.remove, ``CoreSequence.paired, ``CoreSequence.External.keeps,
      ``paired_segment_closed, ``paired_end_closed, ``sailStep_agrees, ``KeyHash.hashReturned,
      ``KeyHash.Writing.finalizing, ``KeyHash.RipemdWriting.finalizing,
      ``KeyHash.RipemdFinalizing.hashed, ``KeyHash.RipemdFinalizing.digest,
      ``KeyHash.Finalizing.digest, ``KeyHash.Hashed.allocate, ``KeyHash.Hashed.allocateFrom,
      ``KeyHash.Hashed.dropFrom, ``KeyHash.Allocated.copyFrom, ``KeyHash.Copied.releaseFrom,
      ``KeyHash.Allocated.copy, ``KeyHash.Copied.release, ``KeyHash.readCommitment,
      ``KeyHash.pushCommitment, ``KeyHash.compareCommitment, ``KeyHash.AtCompare.test,
      ``Memcmp.Reply.zero, ``Memcmp.possible, ``KeyHash.Compared.remove, ``Core.Sha.write,
      ``Core.Sha.finalize, ``Core.Ripemd.write, ``Core.Ripemd.finalize] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs both hashes, the comparison and both releases."
