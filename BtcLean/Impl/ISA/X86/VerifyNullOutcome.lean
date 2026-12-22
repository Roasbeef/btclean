import BtcLean.Impl.ISA.X86.VerifyNullFindReturn
import BtcLean.Impl.ISA.X86.VerifyNullHelperReturn
import BtcLean.Impl.ISA.X86.VerifyNullFalseReturn
import BtcLean.Impl.ISA.X86.VerifyNullReturn
import BtcLean.Impl.ISA.X86.VerifyNullVerifyPath

/-!
  # The two x86-64 VerifyScript returns for an empty signature

  The comparison chooses the continuation. A mismatch fails EQUALVERIFY.
  A match runs CHECKSIG, which pushes false. The interpreter succeeds and
  VerifyScript rejects its final stack item. Both paths retain the caller
  frame and the checked return to the original address.

  Checked claims:
  * Every permitted response on the compared inputs leads to the same public verdict.
  * The returned status distinguishes a false stack item from a comparison failure.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open VerifyWitness (sp)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {key : Script.Token}

/-- The reached comparison leads to the original caller on either branch.
The matching branch includes the one-byte builder, full scan, helper,
interpreter and verifier. The mismatch branch exits at EQUALVERIFY. -/
def NullOutcome [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash key : List UInt8) (origin target u final : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ before evaluated, NullBooleanTest hash key array target u before ∧
    NullOriginal flags key origin before.mem ∧ NullSource hash before.mem ∧
    Decided (flagRegisters flags) live evaluated.mem sp 0x6000 0x5000
      (if Hash160.hash160 key = hash then 2 else 11) false final ∧
    if Hash160.hash160 key = hash then
      ∃ checked handler start t done last,
        NullMatched flags key array origin target before checked ∧
        NullSigInvocation flags hash key origin checked handler start ∧
        NullBuiltPush flags hash key array origin start t done last ∧
        ∃ s exhausted epilogue out returned,
          NullFindReturn hash last s exhausted epilogue out ∧
          NullHelperReturn handler start out returned ∧
          NullPost flags hash key origin returned ∧
          NullFalseResult flags hash key origin returned evaluated ∧
          NullFalseReturn flags key evaluated final
    else
      NullRejected flags key array origin before evaluated ∧
        NullFailureReturn flags key array evaluated final

/-- On the installed scripts, every permitted hash and comparison response
reaches the checked public return through the branch for the actual key. -/
theorem verifyNullReturn (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    NullThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash key.data fun origin target u =>
        ∃ final, NullOutcome flags hash key.data origin target u final := by
  intro caller
  apply (verifyNullCommitment m empty flags seq pk size).extend
  intro origin call result target invoked out u site _ _ reached
  obtain ⟨start, ⟨before, test, original, source, branch⟩, _⟩ := reached
  by_cases same : Hash160.hash160 key.data = hash
  · rw [ite_eq_left same] at branch
    obtain ⟨checked, handler, pass, inv⟩ := branch
    obtain ⟨_, _, _, _, _, eq⟩ := site.prior.1
    obtain ⟨t, done, last, built⟩ := inv.build size
    obtain ⟨s, exhausted, epilogue, back, scan⟩ := built.findReturn size
    obtain ⟨returned, helper, post⟩ := built.post inv pass eq scan.writes scan.count
      scan.result size seq.bounds.1 seq.bounds.2
    obtain ⟨evaluated, eval⟩ := post.exit size
    obtain ⟨final, exit, verdict⟩ := eval.finish size
    refine ⟨final, before, evaluated, test, original, source, ?_⟩
    rw [ite_eq_left same, ite_eq_left same]
    exact ⟨verdict, checked, handler, start, t, done, last, pass, inv, built, s, exhausted,
      epilogue, back, returned, scan, helper, post, eval, exit⟩
  rw [ite_eq_right same] at branch
  obtain ⟨final, exit, verdict⟩ := branch.finish source size
  refine ⟨final, before, start, test, original, source, ?_⟩
  rw [ite_eq_right same, ite_eq_right same]
  exact ⟨verdict, branch, exit⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
