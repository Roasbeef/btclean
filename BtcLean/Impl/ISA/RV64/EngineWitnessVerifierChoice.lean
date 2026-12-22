import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierCapacity
import BtcLean.Impl.ISA.RV64.ExecuteParseSelect

/-!
  # The selection in the enclosing RV64 signature parser

  Checked claims:
  * The caller uses only its saved words, the script fields and the returned tag.
  * The returned tag selects the error preparation or a checked
    read of the active script and its zero separator.
  * The original method, pointer, length and capacity reach the
    success branch, while either error retains the linked interface.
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

/-- The parser has selected one of its two result paths and retains
the original caller frame and both slices. -/
structure VerifierSelected (t w y : State) : Prop where
  /-- The actual parser return begins the selection. -/
  path : CheckedTrace permissions w y
  /-- No writes occur during selection. -/
  mem : y.mem = w.mem
  /-- The real interface tag determines which result path executes. -/
  arm : Selection parserSP (window 0) (t.regs 14) (t.regs 15) w.regs
    (decide (w.regs 11 = 0)) y
  /-- The original argument words remain in the enclosing frame. -/
  saved : ParserSaved y.mem parserSP t.regs
  /-- The three enclosing links still identify the same callers. -/
  links : readLE y.mem parserSP 8 = btcdRV64NewBaseSigVerifierBase + 132 ∧
    readLE y.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728 ∧
    readLE y.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760

/-- The outer parser tests the actual error and reaches the matching
record path using the original script headers and saved arguments. -/
theorem ParseReturned.chooseWith {bits : Word}
    (run : ParseReturned t u w method signature key bits)
    (path : ParserPath s t) (engine : t.regs 16 = window 0)
    (text : Loaded live old t.mem btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier
      (TextAccess permissions btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size))
    (fits : (t.regs 14 + -1).toNat ≤ (t.regs 15).toNat)
    (hdr : SliceAt w.mem (window 0 + 128) (window 1) 2 2)
    (current : readLE w.mem (window 0 + 152) 8 = 1)
    (lk : SliceAt w.mem (window 1 + 24) 0x9000 25 25)
    (sep : readLE w.mem (window 0 + 168) 8 = 0) :
    ∃ y, VerifierSelected t w y := by
  obtain ⟨pc, top, _, mem, _, tag, obj⟩ := run.regs
  obtain ⟨saved, links⟩ := run.callerWith path
  have code := text.after run.start.1.kept
  rw [← mem] at code
  have stack : w.regs 2 = parserSP := top
  obtain ⟨y, path, eq, arm⟩ := selectScript code.1 code.2.1 stack (readable (by decide))
    (by decide) (saved.2.2.2.2.2.2.trans engine) saved.2.2.2.2.1 saved.2.2.2.2.2.1
    fits (readable (by decide)) (by decide)
    (pair := window 1) (readable (by decide)) (by decide) hdr.1 hdr.2.1 current sep
    lk.1 lk.2.1 lk.2.2 _ tag obj
  rw [← pc] at path
  refine ⟨y, path, eq, ?_, eq.symm ▸ saved, eq.symm ▸ links⟩
  have check : decide (w.regs 11 = 0) =
      (keyParses key.data && signatureParses signature.data.dropLast) := by
    rw [tag]
    cases keyParses key.data <;> cases signatureParses signature.data.dropLast <;> decide
  rw [check]
  exact arm

/-- The original clear-flag entry provides all the enclosing caller words
and the complete active script for the checked selection. -/
theorem ParseReturned.choose (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ y, VerifierSelected t w y := by
  obtain ⟨fixed, current⟩ := run.fixed entry
  obtain ⟨hdr, _, lk, sep⟩ := fixed.scripts size
  exact run.chooseWith entry.path entry.engine (entry.code 6 rfl) (entry.prefixFits unlock)
    hdr current lk sep

/-- The locking-script bytes in the parser's returned state are
the complete original 25-byte key-hash program. -/
theorem ParseReturned.locking (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) (size : h.length = 20) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      w.mem (0x9000 + word j) = (Script.payToPubKeyHashScript h)[j].toBitVec := by
  intro j hj
  have len := keyHashLength size
  have keep := entry.path.kept.trans run.start.1.kept
  rw [run.regs.2.2.2.1]
  exact (keep.byte (high (by decide) (by decide : (0x9000 : Word).toNat + 25 ≤ 0x4000000))
    (separate (by decide) (by decide) (by decide)) (show j < 25 by omega)).trans
      (entry.receiver.context.locking j hj)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
