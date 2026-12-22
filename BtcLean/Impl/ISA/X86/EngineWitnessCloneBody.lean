import BtcLean.Impl.ISA.Spend.TxCopyHeader
import BtcLean.Impl.ISA.X86.EngineWitnessCloneSlots

/-!
  # The transaction supplied to shallowCopyTx

  Checked claims:
  * The original engine header and every nested record still match
    the selected transaction at the checked copy entry.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

variable {code : List UInt8} {pos : Nat}

/-- Signing and the filter changed only stack words below the engine. -/
theorem CloneCall.kept (call : CloneCall t a) (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 107) : Core.Heap.Preserved live old 296 u.mem a.mem :=
  (cut.kept.trans exit.frame.kept).trans
    (fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap))

/-- The signing layout recovers the selected body after the preserved transaction reads. -/
theorem CloneCall.bodyAtOfLayout {source : Memory}
    (call : CloneCall t a) (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 107)
    (entry : LegacyHashAt source body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig h) :
    TxFixture.BodyAt a.mem (a.regs 0) i body := by
  have hold := transactionKept (entry.kept.trans (call.kept exit cut))
  have tx := layout.bodyAt selected script hold
  rw [call.arg]
  apply tx.moved
  intro k hk
  refine Eq.trans ?_ (entry.tx.sameHeader tx k hk)
  rw [entry.call.args.2.1, call.frame, exit.frame, cut.mem, signingSaved_frame]
  all_goals
    interval_cases k <;> exact separate (by decide) (by decide) (by decide)

/-- At the linked entry AX points at the engine's message, with all
input and output pointers, lengths and script bytes still in order. -/
theorem CloneCall.bodyAt (call : CloneCall t a) (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 107)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt a.mem (a.regs 0) i body := by
  exact CloneCall.bodyAtOfLayout call exit cut entry selected script
    (.fixture entry.tx unlock size input)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
