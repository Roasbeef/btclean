import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReady
import BtcLean.Impl.ISA.Spend.TxCopyBody

/-!
  # The live signing inputs before requesting the digest buffer

  Checked claims:
  * The checked caller preserves the protected regions since digest entry.
  * The original or shortened signing script and every original locking
    script retain their actual bytes through all transaction edits.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {y z j s w : State} {h sig bytes : List UInt8} {input : TxIn}
  {signature key : Script.Token}

/-- The caller's live region survives the separator filter, four
allocations, two row copies, and all three signing passes. -/
theorem SigningReady.kept (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (exit : StripReturned ptr code v t) (cut : SigningCut u v 116)
    (ready : SigningReady body i method ptr code.length z w) :
    Core.Heap.Preserved live old 296 u.mem w.mem :=
  (entry.call.kept exit cut).trans (copied.kept.kept.trans ready.frame.kept)

/-- The reached script bytes are the same at the original locking address
or the deletion buffer, according to the successful removal branch. -/
theorem SigningReady.program (copied : CloneCopied body i method ptr code c y z)
    (ready : SigningReady body i method ptr code.length z w)
    (store : ptr = (if bytes = h then deletionPtr else 0x9000))
    (fit : code.length ≤ 25) (k : Nat) (hk : k < code.length) :
    w.mem (ptr + word k) = code[k].toBitVec := by
  refine (ready.frame.1.byte ?_ ?_ hk).trans (copied.program k hk)
  · rw [store]
    split <;> exact readable ((Nat.add_le_add_left fit _).trans (by decide))
  rw [store]
  split <;> exact separate (by decide) ((Nat.add_le_add_left fit _).trans (by decide))
    (.inl (by decide))

/-- The selected transaction supplies every byte of each original output script. -/
theorem SigningReady.outputBytesOfLayout {source : Memory}
    (site : LegacyHashAt source body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned ptr code v t)
    (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (ready : SigningReady body i method ptr code.length z w)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig h)
    (n : Nat) (hn : n < body.outputs.val.length)
    (k : Nat) (hk : k < body.outputs.val[n].scriptPubKey.code.val.length) :
    w.mem (TxFixture.outputScript body n + word k) =
      body.outputs.val[n].scriptPubKey.code.val[k].toBitVec := by
  have hold := transactionKept (site.kept.trans (ready.kept entry copied exit cut))
  have tx := layout.bodyAt selected script hold
  exact (tx.output n hn).2.2 k hk

/-- Every output script is read from the original nested storage
that the checked call and subsequent edits preserved. -/
theorem SigningReady.outputBytes
    (site : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned ptr code v t)
    (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (ready : SigningReady body i method ptr code.length z w)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (n : Nat) (hn : n < body.outputs.val.length)
    (k : Nat) (hk : k < body.outputs.val[n].scriptPubKey.code.val.length) :
    w.mem (TxFixture.outputScript body n + word k) =
      body.outputs.val[n].scriptPubKey.code.val[k].toBitVec := by
  exact SigningReady.outputBytesOfLayout site cut exit entry copied ready selected script
    (.fixture site.tx unlock size input) n hn k hk

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
