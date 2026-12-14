import BtcLean.Impl.ISA.X86.EngineWitnessConstructedFrame

/-!
  # The verifier fields actually published by CHECKSIG

  Checked claims:
  * The constructor forwards the fourteen stored doublewords.
  * On success the caller reads tag one and all original arguments.
  * On failure its entire 288-byte output remains zero.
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

variable {method : UInt8} {b d : State}

/-- Copying the complete verifier preserves its actual script,
signature, key, engine pointer and low four method bytes. -/
theorem VerifierFields.copied {src dst hashType : Word}
    (fields : VerifierFields out m src hashType)
    (same : SameFields m heap src dst) : VerifierFields out heap dst hashType := by
  have head : readLE heap dst 8 = readLE m src 8 := by simpa using same.atOffset 0 (by decide)
  have step := same.atOffset
  simp only [VerifierFields, SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at fields ⊢
  simp (disch := decide) only [step, head, same.method]
  exact fields

/-- A nil error tag selects the base-verifier kind and embeds its
fields in the result area at the stack pointer restored by RET. -/
theorem Constructed.fields (done : Constructed b d) (back : VerifierRecord out y b)
    (ok : d.regs 0 = 0) :
    readLE d.mem (d.regs 4) 1 = 1 ∧
      VerifierFields out d.mem (d.regs 4 + 8) (y.regs 0) := by
  have nil := done.error.1.symm.trans ok
  have fields := back.fields nil
  rw [back.stack.1] at fields
  rw [done.mem, decide_eq_true nil, done.stack.1]
  obtain ⟨tag, same⟩ := constructorResult_filled b.mem constructorSP
  exact ⟨tag, fields.copied same⟩

/-- A non-nil error tag leaves all 288 bytes at the returned pointer zero. -/
theorem Constructed.empty (done : Constructed b d) (error : d.regs 0 ≠ 0)
    (j : Nat) (hj : j < 36) :
    readLE d.mem (d.regs 4 + word (8 * j)) 8 = 0 := by
  rw [done.mem, decide_eq_false (fun h => error (done.error.1.trans h)), done.stack.1]
  exact constructorResult_empty b.mem constructorSP j hj

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
