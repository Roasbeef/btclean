import BtcLean.Impl.ISA.RV64.VerifyBackupCompare
import BtcLean.Impl.ISA.RV64.VerifyBackupCallerReads
import BtcLean.Impl.ISA.RV64.VerifyBackupHashSelected

/-!
  # RV64 comparison for the selected transaction input

  The choice of all four hash scratch memories precedes the
  comparison request. The request admits a reply, and every
  permitted reply leads to a decision on the same two inputs.

  Checked claims:
  * The result register encodes equality of the key hash and script literal.
  * The original flags, saved stack, witness cursors and checker survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}

open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {block : BtcLean.Block}
open KeyHash (AtCompare Compared)

/-- At the selected input, every legal comparison response produces
the equality bit for the actual key and commitment. The transaction
body, index, flag word and saved stack still identify this spend. -/
theorem compare_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ ptr address array fresh s t,
      HashEntry (supplied := caller) flags sig hash signature key ptr address array fresh s t ∧
      DigestThrough (supplied := caller) flags sig hash signature key ptr address array fresh t
        (fun out => ∃ w z call,
          Committed flags hash signature.data key.data ptr address array fresh s t out w z ∧
          CheckedTrace permissions z call ∧
          AtCompare (supplied := caller) hash signature.data key.data ptr address array
            call (lockingFrame flags s w) ∧
          (∃ reply, Memcmp.Reply 20 call reply) ∧
          ∀ reply, Memcmp.Reply 20 call reply →
            CheckedArrives permissions reply (fun result =>
              Compared (supplied := caller) hash signature.data key.data ptr address array result
                (lockingFrame flags s w) ∧
              result.regs 8 = (if Hash160.hash160 key.data = hash then 1 else 0) ∧
              readLE result.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
              readLE result.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
              SavedPair flags result.mem signature.data key.data ∧
              WitnessView permissions result.mem (s.regs 18) empty ∧
              Core.Legacy.Readback.body result.mem (readLE result.mem (r 14 + 8) 8) = tx.body ∧
              (readLE result.mem (r 14 + 20) 4).toNat = i)) := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  obtain ⟨load, ptr, address, array, fresh, s, t, h, _, _, _, _, view, _⟩ :=
    hash_of_weight flags weight member selected seq lock size
  refine ⟨load, ptr, address, array, fresh, s, t, h, ?_⟩
  apply (h.compare seq size).extend
  rintro out done _ _ ⟨w, z, call, push, path, request, existsReply, every⟩
  refine ⟨w, z, call, push, path, request, existsReply, ?_⟩
  intro reply allowed
  obtain ⟨result, trace, test⟩ := every reply allowed
  have reached := test
  obtain ⟨_, bit, _, _, _, _, _, state⟩ := test
  obtain ⟨_, _, _, ⟨_, frame⟩, _⟩ := state.caller
  have pub := push.published
  have before := entry raw empty flags (seq.pairLength.trans (by decide)) small
  have prior := protectedTransaction (t := t) (flags := flags)
    (h.lock.copiedReads (t := t) h.prior)
  have held : Tokenizer.Keeps Core.Legacy.region raw result.mem :=
    fun a ha => (frame.transaction a ha).trans ((pub.transaction done a ha).trans
      ((prior a ha).trans (before.keep a ha)))
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected held
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨_, _, _, _, _, _, _, _, word, _⟩ := state.control
  have pair := frame.saved pub.saved (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2
  exact ⟨result, trace, reached, bit, word.trans (masks flags).1,
    frame.bit.trans (pub.bit.trans (masks flags).2.2.2.2.1), pair,
    frame.witness h.lock.witness (pub.witness h done view), read, index⟩
end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
