import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierOutput

/-!
  # Preserving the selected RV64 verifier inputs

  Checked claims:
  * Both exits retain the two selected payloads, the engine and
    both script headers.
  * The actual receiver still supplies the selected transaction.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d : State}

/-- All possible scratch changes and result writes after entry to
the value parser stay below the opcode's following spill slots. -/
theorem Constructed.throughWith {bits : Word}
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits) :
    Framed t.mem d.mem 0x7000 (parseScratch + 840) := by
  intro x n gap
  have output : DisjointRead (verifierSP + 296) 288 x n :=
    gap.storeField (parseScratch + 552) 288 (by decide)
  have localCopy : DisjointRead (verifierSP + 64) 224 x n :=
    gap.storeField (parseScratch + 320) 224 (by decide)
  have record : DisjointRead (parserSP + 64) 112 x n :=
    gap.storeField (parseScratch + 144) 112 (by decide)
  rw [built.2.2.1, verifierResult_framed _ _ _ output, verifierLocal_framed _ _ _ localCopy,
    back.frame _ _ record, choice.mem, run.regs.2.2.2.1]
  exact run.start.2.1 _ _ (fun j hj => le_trans (by omega) (gap j hj))

/-- The clear-flag parser follows the same bounded writes. -/
theorem Constructed.through (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key) :
    Framed t.mem d.mem 0x7000 (parseScratch + 840) :=
  built.throughWith back choice run

/-- Every protected program or transaction byte and every mapped
instruction remains live on return to the opcode. -/
theorem Constructed.keptWith {bits : Word} (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits) :
    Core.Heap.Preserved live old 296 t.mem d.mem :=
  fun _ _ span gap =>
    built.throughWith back choice run _ _ (outside (by decide) (by decide) span gap)

/-- The clear-flag call preserves the protected program and transaction. -/
theorem Constructed.kept (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key) :
    Core.Heap.Preserved live old 296 t.mem d.mem :=
  built.keptWith back choice run

/-- The reached constructor fields still include the original engine
and both script headers after the parser and constructor return. -/
theorem Constructed.fixed (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    FromConstructor m i sig h d.mem :=
  entry.fixed.after (fun _ _ read => built.through back choice run _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))

/-- Both argument pointers continue to refer to the actual selected
unlocking data, including the full signature with its hash type. -/
theorem Constructed.slices (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    ParserSlice m d.mem (t.regs 10) (t.regs 11) key.data ∧
    ParserSlice m d.mem (t.regs 13) (t.regs 14) signature.data := by
  have keep := built.kept back choice run
  have slice {ptr len : Word} {bytes : List UInt8} (arg : ParserSlice m t.mem ptr len bytes) :
      ParserSlice m d.mem ptr len bytes :=
    ⟨arg.1, arg.2.1, fun _ hj => (keep.byte arg.2.1.backing arg.2.1.outside hj).trans
      (arg.2.2.1 _ hj), arg.2.2.2⟩
  exact ⟨slice entry.keyBytes, slice entry.sigBytes⟩

/-- The actual engine still contains the selected transaction body
with all eight header words, input records and output records. -/
theorem Constructed.transaction (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key a s t)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt d.mem (t.regs 16 + 8) i body := by
  have hold := transactionKept (entry.kept.trans (built.kept back choice run))
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  rw [entry.engine]
  exact (built.fixed back choice run entry).moved tx hold

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
