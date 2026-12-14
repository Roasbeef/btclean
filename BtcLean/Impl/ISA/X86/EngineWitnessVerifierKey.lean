import BtcLean.Impl.ISA.X86.EngineWitnessEncodingPath

/-!
  # The x86-64 ECDSA public-key parser input

  Checked claims:
  * The checked flag tests return nil for the selected transaction.
  * The two unlocking slices survive with the original hash type, and
    the key slice reaches ECDSAPubKeyParses unchanged.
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

/-- The linked key-parser entry follows two real encoding returns. -/
structure KeyParserEntry (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (s v out t result : State) (method : UInt8) : Prop where
  /-- Both argument slices came from the selected transaction. -/
  encoding : EncodingEntry m body i sig h signature key s v out t method
  /-- Both nil returns precede the actual key-parser call. -/
  path : EncodingPath out t result method
  /-- The public-key argument is the original key. -/
  keyBytes : ParserSlice result.mem (result.regs 0) (result.regs 3) key.data
  /-- The signature remains available for the second parser. -/
  sigBytes : ParserSlice result.mem (out.regs 7) (out.regs 6) signature.data
  /-- The transaction remains installed in the original receiver. -/
  transaction : TxFixture.BodyAt result.mem (out.regs 9 + 8) i body
  /-- The construction and locking fields still refer to the original input. -/
  fixed : FromConstructor m i sig h result.mem
  /-- The public-key parser is mapped and executable. -/
  loaded : Loaded live old result.mem btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses
    (UserSpan permissions.executable btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses.size)

/-- For the matching legacy key hash the same selected key and signature
reach the public-key parsing call without assuming a parsing outcome. -/
theorem verifierKey (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out t result method,
        KeyParserEntry m body i sig h signature key s v out t result method := by
  apply CheckSigThroughIn.continueWith (verifierEncoding bounds selected script unlock size same)
  rintro _ s _ _ _ ⟨v, out, t, method, entry⟩
  obtain ⟨result, path⟩ := entry.parseKey
  have frame := path.held.frame
  have kept := path.held.kept
  have hold := transactionKept (entry.parser.kept.trans kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := entry.parser.fixed.after (fun _ _ read => frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  obtain ⟨kg, sg⟩ := entry.parser.separated unlock
  have pk := entry.parser.keyBytes
  have sb := entry.parser.sigBytes
  refine ⟨v, out, t, result, method, entry, path, ?_,
    ⟨sb.1, sb.2.1, fun j hj => (frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩,
    ?_, fixed, (entry.parser.code 1 rfl).after kept⟩
  · rw [path.args.1, path.args.2.1]
    exact ⟨pk.1, pk.2.1, fun j hj => (frame.byte kg hj).trans (pk.2.2.1 j hj), pk.2.2.2⟩
  rw [entry.parser.engine]
  exact fixed.moved tx hold

/-- A matching input from a block within the weight limit reaches the
linked ECDSAPubKeyParses entry with the original key for every scratch choice. -/
theorem verifierKey_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out t result method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key s v out t result method :=
  verifierKey (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
