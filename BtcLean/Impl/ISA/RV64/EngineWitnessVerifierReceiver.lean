import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierScripts
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierTransaction

/-!
  # The actual RV64 legacy verifier receiver

  Checked claims:
  The constructor receives the Engine in x16. The transaction embedded
  in this object is a shallow copy. Its slice headers still refer to the
  same represented input and output records in the caller's memory.

  Checked claims:
  * At the callee entry the complete stripped transaction is available
    through x16 + 8, and x16 + 72 names the selected input.
  * Both script headers, the locking index, separator and cache words are
    those of the reached engine. No signature check is assumed.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

variable {body : TxBody} {input : TxIn}

/-- A copy of the eight preserved words still points to all nested input
and output records in the caller's memory. -/
theorem FromConstructor.moved (fixed : FromConstructor m i sig h heap)
    (caller : TxFixture.BodyAt heap 0x2000 i body) (kept : TxFixture.Kept m heap) :
    TxFixture.BodyAt heap (window 0 + 8) i body := by
  apply caller.moved
  intro j hj
  apply (fixed.transaction.2 j hj).trans
  symm
  apply kept.read
  intro k hk
  left
  interval_cases j <;> norm_num [word] <;> omega

/-- The reached legacy constructor sees the selected stripped transaction
and both scripts through its actual receiver argument. -/
structure VerifierReceiver (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (a t : State) : Prop where
  /-- The two slices and code come from this invocation. -/
  context : VerifierContext body i sig h signature key a t
  /-- The fixed fields agree with the selected constructor. -/
  fixed : FromConstructor m i sig h t.mem
  /-- The transaction header is embedded in the passed engine. -/
  transaction : TxFixture.BodyAt t.mem (t.regs 16 + 8) i body
  /-- The input index accompanies this transaction. -/
  selected : readLE t.mem (t.regs 16 + 72) 8 = word i
  /-- The active script is the locking script. -/
  current : readLE t.mem (t.regs 16 + 152) 8 = 1
  /-- The separator still identifies the start of the locking script. -/
  separator : readLE t.mem (t.regs 16 + 168) 8 = 0
  /-- The receiver has two script headers. -/
  scripts : SliceAt t.mem (t.regs 16 + 128) (window 1) 2 2
  /-- The first header denotes the selected scriptSig. -/
  unlocking : SliceAt t.mem (window 1) 0xc000 (word sig.length) (word sig.length)
  /-- The second header denotes the full key-hash script. -/
  locking : SliceAt t.mem (window 1 + 24) 0x9000 25 25
  /-- Both cache pointers are nil. -/
  caches : readLE t.mem (t.regs 16 + 88) 8 = 0 ∧ readLE t.mem (t.regs 16 + 96) 8 = 0

/-- The selected input and matching key hash reach the actual legacy
constructor. Its engine carries the same transaction and both scripts. -/
theorem verifierReceiver (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ t, VerifierReceiver m body i sig h signature key a t := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, images⟩ := verifierInstalled valid fit unlock size input
  apply CheckSigThroughIn.continueWith (baseVerifierHolding valid fit unlock size same installed)
  rintro z a call code ⟨t, run, fixed, index⟩
  have ctx := run.context call code bounds selected script unlock size installed images
  obtain ⟨scripts, first, second, sep⟩ := fixed.scripts size
  have bodyAt := fixed.moved ctx.transaction (transactionKept (run.kept call))
  refine ⟨t, ctx, fixed, ?_, ?_, ?_, ?_, ?_, first, second, ?_⟩
  all_goals rw [run.engine]
  · exact bodyAt
  · exact fixed.transaction.1
  · exact index
  · exact sep
  · exact scripts
  · exact fixed.caches

/-- Block weight bounds the stripped transaction layout. For a matching
two-push spend the selected receiver has the complete transaction header. -/
theorem verifierTransaction_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ t, VerifierReceiver m tx.body i input.scriptSig.code.val h signature key a t :=
  verifierReceiver (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
