import BtcLean.Impl.ISA.X86.VerifyUnlockModeLive

/-!
  # The x86-64 regular signing version path from the two pushes

  The final byte of the actual signature selects this path.
  The preimage prefix is independent of the functional signature
  test. The checked machine continuation stops at the first write.

  Checked claims:
  * All earlier admitted calls reach the writer on the same transaction.
  * Each legal first response resumes with the four-byte version buffered.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {method : UInt8}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- The path from the script input reaches the receiver for every
admitted earlier response. A first Write exists for every scratch
memory, and each response gives the stated continuation. -/
def ModeThrough (method : UInt8) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (sig pub : Script.Token)
    (next : Word → Word → Word → State → State → State → State → State → Prop) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  ComparedThrough input.scriptSig.code.val hash sig.data pub.data
    (fun array ptr address _ v u => ∃ t d ctor back call,
      LegacyDecision tx i coin hash sig.data pub.data ptr address array method v u t d ∧
      ModeVersion method d ctor back call ∧
      ∀ scratch, (∃ out, writeReply scratch call = some out) ∧
        ∀ out, writeReply scratch call = some out →
          ModeWritten method tx i coin hash sig.data pub.data ptr address array
            v u t d ctor back call scratch out ∧
          next ptr address array v u t d out)

/-- Any property established for the actual first response holds
throughout the selected two-push route, without a writer premise. -/
theorem reachModeVersion (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : Word → Word → Word → State → State → State → State → State → Prop}
    (after : ∀ {ptr address array v u t d ctor back call scratch out},
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch out →
      next ptr address array v u t d out) :
    ModeThrough method tx i input coin hash sig pub next := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacyDecision limits selected seq pk size same good).extend
  intro array ptr address fresh call result v invoked before u site released
  rintro ⟨got, t, d, route⟩
  have eq := Option.some.inj (route.entry.reached.last.symm.trans last)
  subst got
  have bound := (seq.bounds sig (by simp)).2
  obtain ⟨ctor, back, writer, entered⟩ := route.callModeVersion regular size bound
  refine ⟨t, d, ctor, back, writer, route, entered, ?_⟩
  intro scratch
  obtain ⟨response, all⟩ := entered.written route limits selected size bound scratch
  exact ⟨response, fun out h => ⟨all out h, after (all out h)⟩⟩

/-- The selected block input reaches the ordinary receiver with the
independent preimage prefix and the expected signature test from the
same locking and unlocking scripts. This does not finalize the hash. -/
theorem reachModeVersion_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ModeThrough method tx i input coin hash sig pub (fun _ _ _ _ _ _ d out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + 262 ∧
      Core.Sha.Buffered out.mem writerContext (modePrefix method tx i hash sig.data) ∧
      BodyAt out.mem tx.body) := by
  have limits := Spend.TxLimits.of_weight weight member
  apply reachModeVersion limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch out h
  exact ⟨h.decision.agrees weight member ordered selected spent seq pk size same good,
    h.result.1, h.result.2.2.2.2,
    (h.fields limits selected size (seq.bounds sig (by simp)).2).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
