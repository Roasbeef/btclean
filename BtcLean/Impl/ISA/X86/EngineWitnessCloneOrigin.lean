import BtcLean.Impl.ISA.X86.EngineWitnessCloneCopied

/-!
  # The original engine transaction after copying

  Checked claims:
  * The eight words of the original transaction, both tables
    and all script bytes survive the copying procedure.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {sig hash : List UInt8} {signature key : Script.Token} {input : TxIn} {w : State}

/-- The signing layout recovers the selected body after the preserved transaction reads. -/
theorem CloneCopied.bodyAtOfLayout {source : Memory} (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (exit : StripReturned ptr code v t) (cut : SigningCut u v 107)
    (site : LegacyHashAt source
      body i hash signature.data method w s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig hash)
    (copied : CloneCopied body i method ptr code a b z) :
    TxFixture.BodyAt z.mem (window 0 + 8) i body := by
  have keep := (site.kept.trans (entry.call.kept exit cut)).trans (start.kept copied.kept)
  have old := layout.bodyAt selected script (transactionKept keep)
  apply old.moved
  intro k hk
  refine Eq.trans ?_ (entry.tx.sameHeader old k hk)
  rw [entry.call.arg]
  exact start.original copied.kept
    (by interval_cases k <;> decide) (by interval_cases k <;> decide)

/-- The saved engine pointer still names the same complete message,
including the source rows and both input and output script arenas. -/
theorem CloneCopied.bodyAt (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (exit : StripReturned ptr code v t) (cut : SigningCut u v 107)
    (site : LegacyHashAt (verifierMemory body i input sig hash)
      body i hash signature.data method w s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : hash.length = 20)
    (copied : CloneCopied body i method ptr code a b z) :
    TxFixture.BodyAt z.mem (window 0 + 8) i body := by
  exact CloneCopied.bodyAtOfLayout entry start exit cut site selected script
    (.fixture site.tx unlock size input) copied

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
