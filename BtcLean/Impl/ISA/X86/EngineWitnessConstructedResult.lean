import BtcLean.Impl.ISA.X86.EngineWitnessConstructedFields

/-!
  # The x86-64 CHECKSIG caller receives the parser's decision

  Checked claims:
  * The actual returned interface distinguishes both outcomes,
    including a method byte of zero.
  * Failure excludes independent verification for every digest.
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

/-- The constructor receives a nil interface exactly when both
arguments parse, even when the selected hash-type byte is zero. -/
theorem Constructed.accepted (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key) :
    d.regs 0 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  rw [done.error.1, back.error.1, choice.values.2]
  exact run.accepted

/-- A non-nil parse error excludes independent ECDSA verification
for every digest without assuming the transaction's signature hash. -/
theorem Constructed.rejected (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (error : d.regs 0 ≠ 0) (digest : List UInt8) :
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false :=
  run.rejected (fun ok => error ((done.accepted back choice run).mpr (run.accepted.mp ok))) digest

/-- On success CHECKSIG receives the measured kind and the full
argument record with the original hash-type byte. -/
theorem Constructed.payload (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (ok : d.regs 0 = 0) :
    readLE d.mem (d.regs 4) 1 = 1 ∧
      VerifierFields out d.mem (d.regs 4 + 8) (method.toBitVec.zeroExtend 64) := by
  obtain ⟨_, _, _, _, _, _, _, _, code, _⟩ := run.regs
  have valid := (done.accepted back choice run).mp ok
  rw [← Bool.and_eq_true] at valid
  rw [ite_eq_left valid] at code
  have fields := done.fields back ok
  rw [choice.values.1, code] at fields
  exact fields

/-- On failure CHECKSIG regains the exact linked error type and object. -/
theorem Constructed.failed (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (err : d.regs 0 ≠ 0) :
    d.regs 0 = btcdAMD64ErrorStringITabBase ∧ d.regs 3 = btcdAMD64ECDSAParseErrorBase := by
  obtain ⟨_, _, _, _, _, _, _, _, _, tag, ptr⟩ := run.regs
  have bad := mt (done.accepted back choice run).mpr err
  have ne : w.regs 3 ≠ 0 := mt run.accepted.mp bad
  have arm := choice.arm
  rw [ite_eq_right ne] at arm
  rw [← Bool.and_eq_true] at bad
  rw [ite_eq_right bad] at tag ptr
  rw [done.error.1, done.error.2, back.error.1, back.error.2, choice.values.2,
    ite_eq_right ne, arm.2]
  exact ⟨tag, ptr⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
