import BtcLean.Impl.ISA.RV64.EngineWitnessParserInputs

/-!
  # The RV64 CHECKSIG path to the legacy byte parser

  Checked claims:
  * The parser receives the selected scriptSig's two payloads and the
    actual engine containing the selected stripped transaction.
  * The block weight bound supplies all caller layout bounds.
  * The claim stops at entry, before decoding the hash type or interpreting
    either the signature or the public key.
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

open BtcLean.Impl.ISA.Scan (Framed)

/-- At the selected parser entry both real input slices and the engine's
transaction fields remain tied to the original constructor. -/
structure ParserEntry (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (a s out : State) : Prop where
  /-- Both script headers and the index come from this receiver. -/
  receiver : VerifierReceiver m body i sig h signature key a s
  /-- The selected constructor reached the byte parser by two actual calls. -/
  path : ParserPath s out
  /-- The guard still has its caller value. -/
  guard : readLE out.mem (0x6000 + 16) 8 = 0x7000
  /-- The first slice addresses the key in the second push. -/
  keyBytes : ParserSlice m out.mem (out.regs 10) (out.regs 11) key.data
  /-- The second slice addresses the signature in the first push. -/
  sigBytes : ParserSlice m out.mem (out.regs 13) (out.regs 14) signature.data
  /-- The actual engine follows the two slices. -/
  engine : out.regs 16 = window 0
  /-- The script flags are still zero. -/
  flags : readLE out.mem (out.regs 16 + 0) 4 = 0
  /-- The selected transaction remains accessible through the engine. -/
  transaction : TxFixture.BodyAt out.mem (out.regs 16 + 8) i body
  /-- The active index still selects the locking script. -/
  current : readLE out.mem (out.regs 16 + 152) 8 = 1
  /-- The protected engine and script fields persist. -/
  fixed : FromConstructor m i sig h out.mem
  /-- The selected scripts, transaction and protected image bytes survive both calls. -/
  kept : Core.Heap.Preserved live old 296 m out.mem
  /-- All nine linked methods are still executable. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old out.mem base bytes (TextAccess permissions base bytes.size)

/-- For matching commitments the two nonempty push payloads and the selected
transaction reach the linked parser through the same constructor calls. -/
theorem verifierParser (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s out, ParserEntry m body i sig h signature key a s out := by
  apply CheckSigThroughIn.continueWith (verifierReceiver bounds selected script unlock size same)
  rintro z a call _ ⟨s, receiver⟩
  have ctx := receiver.context
  obtain ⟨out, route⟩ := ctx.invoke
  obtain ⟨pk, sb⟩ := route.inputs ctx.call call unlock
  have kept := (ctx.call.kept call).trans route.kept
  have fixed := route.fixed receiver.fixed
  have hold := transactionKept kept
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have engine := route.args.2.1
  refine ⟨s, out, receiver, route, ?_, pk, sb, engine.trans ctx.call.engine,
    route.flags ctx.call call, ?_, ?_, fixed, kept, fun j idx => (ctx.code j idx).after route.kept⟩
  · exact (route.frame _ _ (separate (by decide) (by decide) (by decide))).trans ctx.guard
  · rw [engine, ctx.call.engine]
    exact fixed.moved tx hold
  rw [engine]
  exact (route.frame _ _ (by
    rw [ctx.call.engine]
    exact separate (by decide) (by decide) (by decide))).trans receiver.current

/-- Block weight bounds the stripped transaction layout. For a matching
two-push spend the byte parser receives both slices and the same transaction. -/
theorem verifierParser_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s out, ParserEntry m tx.body i input.scriptSig.code.val h signature key a s out :=
  verifierParser (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
