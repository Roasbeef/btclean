import BtcLean.Impl.ISA.RV64.EngineWitnessPatternOutput

/-!
  # The materialized operands to the RV64 deletion loop

  Checked claims:
  * The linked helper receives all 25 locking-script bytes and the
    exact push of the selected input signature, including hash type.
  * Interpreting these two actual memory ranges by the independent
    Script rule gives the signing code of the selected transaction.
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

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f : State}

/-- Both measured slices and the active code image at the inner
deletion call come from this encoder return. -/
structure PatternFind (h bytes : List UInt8) (z f : State) : Prop where
  /-- The three register moves and loads precede the checked call. -/
  trace : CheckedTrace permissions z f
  /-- The PC identifies the real deletion loop. -/
  pc : f.pc = btcdRV64FindAndDeleteBase
  /-- removeSignature resumes at the measured return site. -/
  link : f.regs 1 = btcdRV64RemoveSignatureBase + 84
  /-- The caller stack and goroutine are live. -/
  caller : f.regs 2 = patternEntrySP ∧ f.regs 27 = 0x6000
  /-- The original script, count and capacity are restored. -/
  program : f.regs 10 = 0x9000 ∧ f.regs 11 = 25 ∧ f.regs 12 = 25
  /-- The second slice spans the freshly built encoding. -/
  pattern : f.regs 13 = patternPtr ∧ f.regs 14 = word (Script.pushEncoding bytes).length ∧
    f.regs 15 = word (Script.pushEncoding bytes).length
  /-- Neither operand was overwritten by the call. -/
  mem : f.mem = z.mem
  /-- The split-stack guard has its original value. -/
  guard : readLE f.mem (0x6000 + 16) 8 = 0x7000
  /-- The reached instruction image is present and executable. -/
  code : Loaded live old f.mem btcdRV64FindAndDeleteBase btcdRV64FindAndDelete
    (TextAccess permissions btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
  /-- The first slice contains the entire locking program. -/
  script : ∀ i (hi : i < (Script.payToPubKeyHashScript h).length),
    f.mem (f.regs 10 + word i) = (Script.payToPubKeyHashScript h)[i].toBitVec
  /-- The second slice contains the encoded full signature. -/
  push : ∀ i (hi : i < (Script.pushEncoding bytes).length),
    f.mem (f.regs 13 + word i) = (Script.pushEncoding bytes)[i].toBitVec

/-- Returning from the encoder leads to the real deletion call with
the locking program and the freshly encoded signature in that order. -/
theorem PatternOutput.find (result : PatternOutput j signature.data y z)
    (call : RemovalCall m h signature t x j) (copy : PatternCopy signature.data w y)
    (size : h.length = 20) : ∃ f, PatternFind h signature.data z f := by
  have helper := (call.code 5 rfl).after result.kept
  obtain ⟨f, path, pc, link, sp, g, addr, len, cap, ptr, n, total, mem⟩ :=
    patternFind (r := z.regs) helper.1 helper.2.1 (readable (by decide)) (by decide)
      result.caller.1 result.program
  rw [← result.pc] at path
  have argument := ptr.trans result.args.1
  refine ⟨f, path, pc, link, ⟨sp, g.trans result.caller.2⟩, ⟨addr, len, cap⟩,
    ⟨argument, n.trans result.args.2.1, total.trans result.args.2.2⟩, mem, ?_, ?_, ?_, ?_⟩
  · rw [mem]
    exact (result.kept _ _ (low (by decide))
      (separate (by decide) (by decide) (by decide))).trans call.guard
  · rw [mem]
    exact (call.code 4 rfl).after result.kept
  · intro i hi
    rw [addr, mem]
    have src := call.bytes i hi
    rw [call.program.1] at src
    exact (result.kept.byte (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (hi.trans_eq (keyHashLength size))).trans src
  · rw [argument, mem, result.mem]
    exact copy.output

/-- Applying the independent deletion rule to the two memory slices
at this call gives the selected key hash signing code. -/
theorem PatternFind.inputs (find : PatternFind h bytes z f) (size : h.length = 20)
    (limit : bytes.length ≤ 520) :
    Script.findAndDelete (ShaReply.argument f.mem (f.regs 10) (f.regs 11))
      (ShaReply.argument f.mem (f.regs 13) (f.regs 14)) = keyHashCode h bytes := by
  have len : f.regs 11 = word (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size, find.program.2.1]
    rfl
  rw [ShaReply.reads len (by rw [keyHashLength size]; decide) find.script,
    ShaReply.reads find.pattern.2.1 ((signatureTotal limit).trans_lt (by decide)) find.push,
    findAndDelete_keyHashCode size]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
