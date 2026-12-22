import BtcLean.Impl.ISA.RV64.VerifyNullEnter
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagPreserved

/-!
  # The selected RV64 spend with an empty signature at HASH160

  Both scripts and the witness test come from the selected transaction
  input and coin. Core enters the locking script with a null signature
  and the supplied public key, then duplicates only the key.

  Checked claims:
  * The protected caller reads survive the dispatch to HASH160.
  * The selected input, witness test and transaction share that dispatch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {key : Script.Token}

open VerifySequenceFixture (live)
open Tokenizer (word)

/-- The protected caller reads at HASH160 match the memory installed
before unlocking, including the checker and both witness cursors. -/
theorem NullHashEntry.copiedReads [supplied : Core.CallerMemory (BitVec 64)]
    {sig : List UInt8} {flags : Flags} {array fresh : Word} {s t : State}
    (h : NullHashEntry flags sig hash key array fresh s t)
    (a : Word) (k : Nat) (safe : Protected live sp low (registers flags 15) a k) :
    readLE t.mem a k = readLE (memory sig (118 :: 169 :: 20 :: (hash ++ [136, 172]))) a k := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := h.lock.call
  have fields : Fields sp (registers flags 15) s.regs := ⟨.inr data, status⟩
  have gap : DisjointRead (child sp + -112) 112 a k := safe.2.1.storeField 32 112 (by decide)
  have header : DisjointRead (s.regs 10) 24 a k := by
    rw [dst]
    exact safe.2.2.1.storeField 56 24 (by decide)
  apply Eq.trans _ (h.lock.keep _ _ safe)
  simpa only [show a + word 0 = a from BitVec.add_zero _] using
    h.prior.field (safe.1.mono moreLive) gap ⟨safe.2.2.2.1, fields.outside safe.2.2⟩
      header 0 k (by simp)

/-- The selected script fields load into the concrete verifier. It
reaches HASH160 with the original witness view and checker memory. -/
theorem nullHashSelected (flags : Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ array fresh s t,
      NullHashEntry (supplied := caller) flags sig hash key array fresh s t ∧
      WitnessView permissions t.mem (s.regs 18) empty ∧
      Tokenizer.Keeps Core.Legacy.region raw t.mem := by
  intro raw empty sig pk r caller
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  have script : pk = 118 :: 169 :: 20 :: (hash ++ [136, 172]) :=
    lock.trans (Spend.keyHashEncoding size)
  have load := entry raw empty flags (seq.length.trans (by decide))
    (show pk.length ≤ 10000 by rw [script]; exact small)
  obtain ⟨s, start⟩ := lockEmpty flags seq small
  obtain ⟨array, fresh, _, dup⟩ := start.duplicate seq size
  obtain ⟨t, h⟩ := dup.enterHash start size
  have view := protectedWitness (t := { s with mem := t.mem }) (flags := flags)
    h.copiedReads start.witness (witness raw empty flags sig small).2.2.2
  have prior := protectedTransaction (t := t) (flags := flags) h.copiedReads
  have keep := load.keep
  rw [script] at keep
  exact ⟨load.reads limits selected, array, fresh, s, t, h, view,
    fun a ha => (prior a ha).trans (keep a ha)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
