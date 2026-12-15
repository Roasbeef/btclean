import BtcLean.Impl.ISA.X86.EngineWitnessCopied

/-!
  # The x86-64 CHECKSIG verifier and the retained parse error

  Checked claims:
  * The two complete copies retain the tag and all verifier fields.
  * If parsing failed the error is unchanged, the verifier is empty
    and independent ECDSA verification fails for every digest.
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

variable {method : UInt8} {b d q : State}

/-- Every doubleword of the active verifier came from the actual
constructor result, including the possibly unused padding bytes. -/
theorem Copied.slot (copy : Copied signature d q) (j : Nat) (fit : j < 36) :
    readLE q.mem (resultSP + 424 + word (8 * j)) 8 =
      readLE d.mem (resultSP + word (8 * j)) 8 := by
  rw [copy.mem, verifierMoves, copyFields_slot _ _ _ 36 (by decide) j fit,
    copyFields_slot _ _ _ 36 (by decide) j fit]

/-- The interface tested by CHECKSIG is nil exactly when both
parsers accepted the supplied arguments. -/
theorem Copied.accepted (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key) :
    q.regs 7 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  rw [copy.error.1]
  exact built.accepted back choice run

/-- On failure the second copy is still completely zero, the
classifier sees the original error and no digest verifies. -/
theorem Copied.rejected (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (bad : q.regs 7 ≠ 0) :
    q.regs 7 = btcdAMD64ErrorStringITabBase ∧ q.regs 6 = btcdAMD64ECDSAParseErrorBase ∧
      (∀ j, j < 36 → readLE q.mem (resultSP + 424 + word (8 * j)) 8 = 0) ∧
      ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
        false := by
  rw [copy.error.1] at bad
  obtain ⟨tag, obj⟩ := built.failed back choice run bad
  have blank := built.empty bad
  rw [built.stack.1] at blank
  exact ⟨copy.error.1.trans tag, copy.error.2.trans obj,
    fun j hj => (copy.slot j hj).trans (blank j hj), built.rejected back choice run bad⟩

private theorem kind (m : Memory) (a : Word) :
    readLE m a 1 = ((readLE m a 8).truncate 8).zeroExtend 64 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- The handler's final verifier contains tag one and the same
four slices, receiver and original method, regardless of padding. -/
theorem Copied.fields (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (ok : q.regs 7 = 0) :
    readLE q.mem (resultSP + 424) 1 = 1 ∧
      VerifierFields out q.mem (resultSP + 432) (method.toBitVec.zeroExtend 64) := by
  obtain ⟨tag, fields⟩ := built.payload back choice run (copy.error.1.symm.trans ok)
  rw [built.stack.1] at tag fields
  refine ⟨?_, fields.copied ?_⟩
  · rw [kind, ← tag, kind d.mem]
    exact congrArg (fun x : Word => (x.truncate 8).zeroExtend 64) (copy.slot 0 (by decide))
  intro i hi
  have same := copy.slot (i + 1) (by omega)
  rw [Nat.mul_add, Nat.add_comm, Nat.mul_one, word, BitVec.ofNat_add] at same
  rw [← BitVec.add_assoc, ← BitVec.add_assoc resultSP 8#64] at same
  exact same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
