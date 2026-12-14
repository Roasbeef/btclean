import BtcLean.Impl.ISA.X86.EngineWitnessParserEntry

/-!
  # The selected transaction reaches parseBaseSigAndPubkey

  Checked claims:
  * On matching the commitment the x86-64 run takes the same original
    two nonempty payloads to the byte parser.
  * The stripped transaction, zero flags and active script index refer
    to the actual receiver at that entry.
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

/-- The two checked parser calls preserve both operands and the original
transaction through the new frame, including its input and output arrays. -/
theorem verifierParser (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out, ParserEntry m body i sig h signature key s v out := by
  apply CheckSigThroughIn.continueWith
    (verifierTransaction bounds selected script unlock size same)
  rintro _ s _ _ _ ⟨v, ctx⟩
  obtain ⟨out, route⟩ := ctx.invoke
  obtain ⟨_, _, _, pc, rsp, bp, _⟩ := route.1
  obtain ⟨_, popped, base⟩ := ctx.call.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, g, _⟩ := popped.path
  have saved := route.kept
  have kept := ctx.call.kept.trans saved
  have fixed := route.fixed ctx.call.fixed
  obtain ⟨pk, sb⟩ := route.inputs ctx unlock
  have engine := route.2.1.2.2.2.2.1
  have hold := transactionKept kept
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  refine ⟨v, out, ctx, route, pc, ⟨rsp, bp, route.2.1.1.trans (base.frame.2.2.1.trans g)⟩,
    ?_, pk, sb, engine.trans ctx.engine, ?_, ?_, ?_, fixed, kept,
    fun j idx => (ctx.code j idx).after saved⟩
  · exact (route.2.2 _ _ (separate (by decide) (by decide) (by decide))).trans
      ctx.call.loaded.guard
  · rw [engine, ctx.engine]
    exact fixed.legacy.2.1
  · rw [engine, ctx.engine]
    exact fixed.moved tx hold
  rw [engine]
  exact (route.2.2 _ _ (by
    rw [ctx.engine]
    exact separate (by decide) (by decide) (by decide))).trans ctx.current

/-- The block weight bound suffices for the selected transaction's
parser entry under the ordinary legacy script conditions. -/
theorem verifierParser_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out, ParserEntry m tx.body i input.scriptSig.code.val h signature key s v out :=
  verifierParser (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
