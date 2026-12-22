import BtcLean.Impl.ISA.RV64.VerifyBackupSelected
import BtcLean.Impl.ISA.RV64.VerifyBackupEnter

/-!
  # The selected RV64 input at OP_HASH160

  The two script fields, the witness comparison and the checker all
  refer to a single transaction. The real interpreter changes its
  working registers as it advances. Its protected memory still gives
  the witness and the transaction the verifier initially passed.

  Checked claims:
  * The protecting frame survives the second opcode dispatch.
  * The selected transaction, index and witness test survive with both stacks.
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

/-- The interpreter still agrees with the loaded caller memory on
every protected read after the second charged dispatch. -/
theorem LockCall.copiedReads [supplied : Core.CallerMemory (BitVec 64)]
    (lock : LockCall flags sig pk signature key ptr address s)
    (prior : Eval.Payload.CopiedReads lockLive s.regs (child sp) s.mem t.mem)
    (a : Word) (k : Nat) (safe : Protected live sp low (registers flags 15) a k) :
    readLE t.mem a k = readLE (memory sig pk) a k := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := lock.call
  have fields : Fields sp (registers flags 15) s.regs := ⟨.inr data, status⟩
  have gap : DisjointRead (child sp + -112) 112 a k := safe.2.1.storeField 32 112 (by decide)
  have header : DisjointRead (s.regs 10) 24 a k := by
    rw [dst]
    exact safe.2.2.1.storeField 56 24 (by decide)
  apply Eq.trans _ (lock.keep _ _ safe)
  simpa only [show a + word 0 = a from BitVec.add_zero _] using
    prior.field (safe.1.mono moreLive) gap ⟨safe.2.2.2.1, fields.outside safe.2.2⟩
      header 0 k (by simp)

/-- A selected two-push P2PKH verification reaches the linked hash
handler with both keys, the expected saved stack, the caller's flags,
the witness cursor test and the original checker body and input index. -/
theorem hash_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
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
      t.pc = coreRV64EvalScriptBase + 1630 ∧
      readLE t.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      readLE t.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
      SavedPair flags t.mem signature.data key.data ∧
      WitnessView permissions t.mem (s.regs 18) empty ∧
      Core.Legacy.Readback.body t.mem (readLE t.mem (r 14 + 8) 8) = tx.body ∧
      (readLE t.mem (r 14 + 20) 4).toNat = i ∧
      DisjointRead address key.data.length fresh key.data.length := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  have script := lock.trans (Spend.keyHashEncoding size)
  obtain ⟨load, ptr, address, s, start, _, _, word, _⟩ :=
    lock_of_weight flags weight member selected seq lock size
  rw [script] at start
  obtain ⟨array, fresh, w, dup⟩ := start.duplicate seq size
  obtain ⟨t, reached⟩ := dup.enterHash start size
  obtain ⟨bit, saved⟩ := reached.backup seq
  have keep := start.copiedReads (t := t) reached.prior
  have view := protectedWitness (t := { s with mem := t.mem }) (flags := flags) keep
    start.witness (witness raw empty flags sig small).2.2.2
  have prior := protectedTransaction (t := t) (flags := flags) keep
  have before := entry raw empty flags (seq.pairLength.trans (by decide)) small
  have held : Tokenizer.Keeps Core.Legacy.region raw t.mem :=
    fun a ha => (prior a ha).trans (before.keep a ha)
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected held
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨load, ptr, address, array, fresh, s, t, reached, reached.target.1,
    reached.args.2.2.1.trans word, bit.trans (masks flags).2.2.2.2.1, saved, view,
    read, index, dup.gap⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
