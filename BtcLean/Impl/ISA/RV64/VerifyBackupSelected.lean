import BtcLean.Impl.ISA.RV64.VerifyBackupLock
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagPreserved
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The selected RV64 P2PKH input at the locking call

  The caller installs the actual checker, witness and both scripts.
  Both branches of the P2SH selector use that same memory.

  Checked claims:
  * Both branches reach the second call with the original flags and two pushes.
  * The selected input, body and witness comparison survive the copy and fills.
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

/-- For a selected two-push P2PKH spend in a block within the weight
limit, the verifier calls EvalScript on the locking script with both
original payloads, the supplied flags and the original checker. -/
theorem lock_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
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
    ∃ ptr address t,
      LockCall (supplied := caller) flags sig pk signature key ptr address t ∧
      t.pc = coreRV64EvalScriptBase ∧ t.regs 1 = coreRV64VerifyScriptBase + 328 ∧
      t.regs 12 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      SavedPair flags t.mem signature.data key.data ∧
      WitnessView permissions t.mem (t.regs 18) empty ∧
      Core.Legacy.Readback.body t.mem (readLE t.mem (r 14 + 8) 8) = tx.body ∧
      (readLE t.mem (r 14 + 20) 4).toNat = i ∧
      Core.Output.Holds t.mem (headers 2) ptr (ptr + word signature.data.length) signature.data ∧
      Core.Output.Holds t.mem (headers 2 + 24) address
        (address + word key.data.length) key.data := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  have small : pk.length ≤ 10000 := by
    unfold pk
    rw [lock, Spend.keyHashLength size]
    decide
  have load := entry raw empty flags (seq.pairLength.trans (by decide)) small
  obtain ⟨array, capacity, ptr, address, s, unlocked⟩ := pair flags seq small
  obtain ⟨t, ready⟩ := unlocked.lock seq small
  have view := protectedWitness (t := t) (flags := flags) ready.keep ready.witness
    (witness raw empty flags sig small).2.2.2
  have prior := protectedTransaction (t := t) (flags := flags) ready.keep
  have keep : Tokenizer.Keeps Core.Legacy.region raw t.mem :=
    fun a ha => (prior a ha).trans (load.keep a ha)
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected keep
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨load.reads limits selected, ptr, address, t, ready,
    ready.call.1.trans (eval_location 0), ready.call.2.1,
    ready.call.2.2.2.2.1.trans (masks flags).1, ready.backup, view, read, index,
    ready.stack.entries.head, ready.stack.entries.tail.head⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
