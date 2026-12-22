import BtcLean.Impl.ISA.X86.VerifyZeroHash
import BtcLean.Impl.ISA.X86.VerifyNullOutcome

/-!
  # Completing the x86-64 verification from the reached hash handler

  After the first interpreter returns, the remaining steps depend on the
  empty signature and the key in the active stack. The proof keeps the
  original scriptSig in caller memory while the hash and comparison
  services choose their permitted replies.

  Checked claims:
  * Every permitted reply reaches the comparison test on the original key and commitment.
  * A match reaches CHECKSIG and the false-stack return. A mismatch fails EQUALVERIFY.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {flags : Script.Flags} {sig hash key : List UInt8}
  {origin call result target invoked out u : State}

private theorem finishZero [Core.CallerMemory (BitVec 64)]
    (site : AtNullCompare hash key (Core.SequencePool.headers 4) (Core.SequencePool.payload 2)
      call result target invoked)
    (released : NullOperands hash key (Core.SequencePool.headers 4) (Core.SequencePool.payload 2)
      target out u)
    (original : NullOriginal flags key origin u.mem)
    (size : hash.length = 20) (bounds : 0 < key.length ∧ key.length ≤ 520) :
    ∃ final, NullOutcome flags hash key origin target u final := by
  obtain ⟨before, test, saved⟩ := testNullBoolean site released original size
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  have source := (handler.loaded size test.reads).1
  by_cases same : Hash160.hash160 key = hash
  · obtain ⟨checked, pass⟩ := test.pass released handler saved size same
    obtain ⟨entry, dispatched⟩ := pass.dispatch released.earlier handler size
    obtain ⟨start, inv⟩ := dispatched.invoke size
    obtain ⟨t, done, last, built⟩ := inv.build size
    obtain ⟨s, exhausted, epilogue, back, scan⟩ := built.findReturn size
    obtain ⟨returned, helper, post⟩ := built.post inv pass handler scan.writes scan.count
      scan.result size bounds.1 bounds.2
    obtain ⟨evaluated, eval⟩ := post.exit size
    obtain ⟨final, exit, verdict⟩ := eval.finish size
    refine ⟨final, before, evaluated, test, saved, source, ?_⟩
    rw [ite_eq_left same, ite_eq_left same]
    exact ⟨verdict, checked, entry, start, t, done, last, pass, inv, built, s, exhausted,
      epilogue, back, returned, scan, helper, post, eval, exit⟩
  obtain ⟨evaluated, failed⟩ := test.fail handler size saved same
  obtain ⟨final, exit, verdict⟩ := failed.finish source size
  refine ⟨final, before, evaluated, test, saved, source, ?_⟩
  rw [ite_eq_right same, ite_eq_right same]
  exact ⟨verdict, failed, exit⟩

/-- A reached HASH160 handler with a null signature and a bounded key
continues to the original verifier return under every permitted hash
and comparison response, regardless of the first push's encoding. -/
theorem NullAtHash.verifyReturn {s t dup v : State}
    (path : NullAtHash flags (flagMemory m empty sig (Script.payToPubKeyHashScript hash))
      sig hash key s t dup v)
    (size : hash.length = 20) :
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    NullThroughCompare flags (flagMemory m empty sig (Script.payToPubKeyHashScript hash))
      sig hash key fun origin target u =>
        ∃ final, NullOutcome flags hash key origin target u final := by
  intro supplied
  have bounds := path.1.size
  obtain ⟨back, call, writer⟩ := path.write (path.images size) size bounds.2
  refine ⟨s, t, dup, v, back, call, path, writer, fun first => ?_⟩
  obtain ⟨out, written⟩ := writer.returned first
  obtain ⟨fin, final⟩ := writer.finalizing written
  refine ⟨out, fin, written, final, fun second => ?_⟩
  obtain ⟨done, sha⟩ := final.returned second
  obtain ⟨ripemd, entered⟩ := writer.ripemdAt sha
  have liveAt := writer.live size entered.effects
  obtain ⟨ready, init⟩ := entered.construct liveAt.constants
  obtain ⟨callAt, writing⟩ := writeNullDigest init liveAt
  refine ⟨done, ripemd, sha, entered, liveAt, ready, callAt, init, writing, fun third => ?_⟩
  obtain ⟨written, response⟩ := writing.returned third
  obtain ⟨finish, last⟩ := finishNullDigest response writing liveAt
  refine ⟨written, finish, response, last, fun fourth => ?_⟩
  obtain ⟨result, returned⟩ := last.returned fourth
  have digest := path.digested size writer entered returned
  obtain ⟨ended, published⟩ := digest.publish size bounds.2
  refine ⟨result, ended, returned, digest, published, ?_⟩
  have source : NullSource hash ended.mem := by
    refine ⟨sig, flags, key, s, path.1.lock, ?_⟩
    intro a n gap
    exact (published.external path writer entered returned a n gap.outer).trans
      (path.1.lock.frame.1 a n gap.1).symm
  have caller := published.caller path writer entered returned
  obtain ⟨checked, literal⟩ := published.literal source caller size
  have pushed := literal.pushed published
  obtain ⟨target, invoked, route, site, library, original⟩ := literal.compare pushed size
  refine ⟨checked, target, invoked, literal, pushed, route, site, library, original,
    fun ret reply scratch volatile => ?_⟩
  have back := site.returned ret scratch volatile
  obtain ⟨out, tested⟩ := site.test reply back
  obtain ⟨u, released⟩ := tested.released site.prior size rfl published.earlier
  have kept := original.after (comparisonNullKeeps tested released)
  exact ⟨back, out, u, tested, released, kept, finishZero site released kept size bounds⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
