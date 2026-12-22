import BtcLean.Impl.ISA.RV64.VerifyBackupObserved
import BtcLean.Impl.ISA.RV64.VerifyBackupHashSelected

/-!
  # RV64 P2PKH through the commitment reader

  Keep the physical stack result together with the original input.
  The selected index and transaction come from reading that result's
  own checker, even after the hash methods have used independent scratch.

  Checked claims:
  * The active top is HASH160 of the second unlocking push.
  * The verifier keeps both return frames and the correct saved stack.
  * The checker, witness comparison and flag argument refer to the same input.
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

open SequencePool (payload)

/-- Under the block weight bound, the selected two-push execution
reaches the reader after HASH160. Its third item is the computed
digest, and the same transaction, index, witness and flags survive
all four independent method responses. -/
theorem digest_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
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
        (fun out => ∃ w,
          Published flags hash signature.data key.data ptr address array fresh s t out w ∧
          w.pc = coreRV64EvalScriptBase + 372 ∧
          Core.Output.Holds w.mem (array + 48) (payload 2) (payload 2 + 20)
            (Hash160.hash160 key.data) ∧
          readLE w.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
          readLE w.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
          SavedPair flags w.mem signature.data key.data ∧
          WitnessView permissions w.mem (s.regs 18) empty ∧
          Core.Legacy.Readback.body w.mem (readLE w.mem (r 14 + 8) 8) = tx.body ∧
          (readLE w.mem (r 14 + 20) 4).toNat = i) := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  obtain ⟨load, ptr, address, array, fresh, s, t, h, _, _, _, _, view, _⟩ :=
    hash_of_weight flags weight member selected seq lock size
  refine ⟨load, ptr, address, array, fresh, s, t, h, ?_⟩
  apply (h.stackHash seq size).extend
  rintro out done _ _ ⟨w, run⟩
  have before := entry raw empty flags (seq.pairLength.trans (by decide)) small
  have prior := protectedTransaction (t := t) (flags := flags)
    (h.lock.copiedReads (t := t) h.prior)
  have held : Tokenizer.Keeps Core.Legacy.region raw w.mem :=
    fun a ha => (run.transaction done a ha).trans ((prior a ha).trans (before.keep a ha))
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected held
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨pc, _, _, word, _, _, _, digest⟩ := run.observed
  exact ⟨w, run, pc, digest, word, run.bit.trans (masks flags).2.2.2.2.1,
    run.saved, run.witness h done view, read, index⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
