import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerInspect

/-!
  # The checker's false return to EvalChecksig

  A matching HASH160 commitment still admits malformed public keys.
  Here the real checker rejects at its first shape test, independently
  of the digest and without a signature service.

  Checked claims:
  * Each admitted execution reaches the checker's actual false return
    with both script vectors and the caller's other arguments intact.
  * There is such an execution for every matching key of the wrong shape.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A checked call to the transaction checker has returned false at
the real link, before EvalChecksig publishes the result. -/
structure BadKey (hash signature key : List UInt8) (ptr address array : Word)
    (s t u : State) : Prop where
  /-- The method receives the same argument vectors as the original call. -/
  path : ∃ w, AtChecker hash signature key ptr address array s t w ∧
    Returns permissions w (· = u) ∧ GetOp.Restored w.regs u.regs ∧
    Framed w.mem u.mem deleteFrame 224
  /-- The actual return reaches the Boolean store. -/
  pc : u.pc = coreRV64EvalCheckSigBase + 530
  /-- The checker supplied false in the result register. -/
  zero : u.regs 10 = 0
  /-- The caller retained all its nonvolatile arguments. -/
  live : CheckLive array u.regs
  /-- The helper can continue when NULLFAIL is disabled. -/
  one : u.regs 24 = 1
  /-- Both stack vectors, the script code and all saved values are intact. -/
  memory : CodeMemory hash signature key ptr address array t.regs u.mem

/-- A matching key of the wrong shape forces the actual checker to
return zero on each execution reaching CHECKSIG. -/
theorem reachBadKey {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t u,
        BadKey hash signature.data key.data ptr address array s t u) := by
  apply (reachChecker seq pk size matchKey).extend
  rintro ptr address array s _ ⟨t, w, h⟩
  obtain ⟨pos, bound⟩ := seq.bounds key (by simp)
  obtain ⟨pre, u, trace, decoded, step, pc, zero, keep, live, one, frame, inputs⟩ :=
    h.reject size pos bound bad
  exact ⟨t, u, ⟨w, h, ⟨pre, u, trace, decoded, step, rfl⟩, keep, frame⟩,
    pc, zero, live, one, inputs⟩

/-- The false return is reachable from each matching pair with an
unsupported tag or a length inconsistent with its tag. -/
theorem existsBadKey {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ ptr address array s t u, BadKey hash signature.data key.data ptr address array s t u :=
  (reachBadKey seq pk size matchKey bad).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
