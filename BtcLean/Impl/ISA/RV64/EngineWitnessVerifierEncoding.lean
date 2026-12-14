import BtcLean.Impl.ISA.RV64.EngineWitnessEncodingRead

/-!
  # The selected RV64 call to checkSignatureEncoding

  Checked claims:
  * The hash type in the caller's spill slot is the selected signature's
    last byte. All bytes before it reach the encoding call.
  * The actual receiver still carries the selected stripped transaction.
    This claim ends before either encoding check executes.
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

variable {method : UInt8}

/-- The parser's frame preserves all live caller regions. -/
theorem encodingKept (call : EncodingCall permissions encodingSP method t u) :
    Core.Heap.Preserved live old 296 t.mem u.mem :=
  fun _ _ span gap => call.frame _ _ (outside (by decide) (by decide) span gap)

/-- A selected payload is unchanged by the argument and hash-type spills. -/
theorem ParserSlice.kept {ptr len : Word} {bytes : List UInt8}
    (arg : ParserSlice m t.mem ptr len bytes)
    (call : EncodingCall permissions encodingSP method t u) :
    ParserSlice m u.mem ptr len bytes :=
  ⟨arg.1, arg.2.1, fun _ hj =>
    ((encodingKept call).byte arg.2.1.backing arg.2.1.outside hj).trans
      (arg.2.2.1 _ hj), arg.2.2.2⟩

/-- The actual prefix passed to the encoding check excludes exactly
the hash type, including when no signature bytes remain. -/
theorem ParserSlice.checkedPrefix
    (arg : ParserSlice m u.mem (t.regs 13) (t.regs 14) signature.data)
    (call : EncodingCall permissions encodingSP method t u) :
    u.regs 12 = word signature.data.dropLast.length ∧
    (∀ j (hj : j < signature.data.dropLast.length),
      u.mem (u.regs 11 + word j) = signature.data.dropLast[j].toBitVec) := by
  refine ⟨call.slice.2.1.trans arg.lastOffset.1, ?_⟩
  intro j hj
  rw [call.slice.1, List.getElem_dropLast]
  exact arg.2.2.1 _ _

/-- The first encoding check receives the original signature except for
the separately saved byte that selects the signature hash type. -/
structure EncodingEntry (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (a s t u : State) (method : UInt8) : Prop where
  /-- The original receiver and parser are on this same path. -/
  parser : ParserEntry m body i sig h signature key a s t
  /-- The selected hash type was the last signature byte. -/
  last : signature.data.getLast? = some method
  /-- The real call passes the shortened slice with the same pointer and capacity. -/
  call : EncodingCall permissions encodingSP method t u
  /-- The last byte was stored as a zero-extended word. -/
  saved : (readLE u.mem (encodingSP + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The complete original key remains readable. -/
  keyBytes : ParserSlice m u.mem (t.regs 10) (t.regs 11) key.data
  /-- The complete original signature remains readable. -/
  sigBytes : ParserSlice m u.mem (t.regs 13) (t.regs 14) signature.data
  /-- The encoding check receives only the bytes preceding the final byte. -/
  prefixBytes : u.regs 12 = word signature.data.dropLast.length ∧
    (∀ j (hj : j < signature.data.dropLast.length),
      u.mem (u.regs 11 + word j) = signature.data.dropLast[j].toBitVec)
  /-- The first argument designates the original engine with zero flags. -/
  receiver : u.regs 10 = window 0 ∧ readLE u.mem (u.regs 10 + 0) 4 = 0
  /-- The receiver still contains the selected transaction. -/
  transaction : TxFixture.BodyAt u.mem (u.regs 10 + 8) i body
  /-- The original fixed engine and script fields remain available. -/
  fixed : FromConstructor m i sig h u.mem
  /-- The actual encoding checker is mapped at the call destination. -/
  loaded : Loaded live old u.mem btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding
    (TextAccess permissions btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding.size)

/-- A matching key hash reaches the signature encoding call with the
selected transaction and the exact signature prefix, without any premise
about signature validity or the hash type. -/
theorem verifierEncoding (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u method, EncodingEntry m body i sig h signature key a s t u method := by
  apply CheckSigThroughIn.continueWith (verifierParser bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, entry⟩
  obtain ⟨method, u, last, call⟩ := entry.encoding
  have kept := encodingKept call
  have hold := transactionKept (entry.kept.trans kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := entry.fixed.after (fun _ _ read => call.frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  have sb := entry.sigBytes.kept call
  refine ⟨s, t, u, method, entry, last, call, call.methodWord, entry.keyBytes.kept call, sb,
    sb.checkedPrefix call, ⟨call.engine.trans entry.engine, ?_⟩, ?_, fixed,
    (entry.code 3 rfl).after kept⟩
  · rw [call.engine]
    exact (call.frame _ _ (by
      rw [entry.engine]
      exact separate (by decide) (by decide) (by decide))).trans entry.flags
  rw [call.engine, entry.engine]
  exact fixed.moved tx hold

/-- The block weight limit supplies the required transaction bounds
at the reached encoding checker entry. -/
theorem verifierEncoding_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s t u method, EncodingEntry m tx.body i input.scriptSig.code.val h
        signature key a s t u method :=
  verifierEncoding (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
