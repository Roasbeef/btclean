import BtcLean.Impl.ISA.VerifyMessage
import BtcLean.Impl.ISA.X86.EngineWitnessEqualTested
import BtcLean.Impl.ISA.X86.ExecuteVerifyMismatch

/-!
  # The x86-64 opcode name and error type

  Checked claims:
  * The real opcode record, interface table and descriptor size
    supply the verifier's string and boxing data.
  * Each field survives all previous checked calls.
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


open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64.EngineWitness (high)

/-- These four reads use the pinned name and type pointers and
the fixture's word for the Go error size. -/
def VerifyFields (heap : Memory) : Prop :=
  readLE heap (record btcdAMD64OpcodesBase 136 + 8) 8 = btcdAMD64EqualVerifyNameBase ∧
  readLE heap (record btcdAMD64OpcodesBase 136 + 16) 8 = 14 ∧
  readLE heap (btcdAMD64ErrorITabBase + 8) 8 = errorType btcdAMD64ErrorITab ∧
  readLE heap (errorType btcdAMD64ErrorITab) 8 = 24

/-- The actual x86-64 records supply the name and type paired
with the 24-byte error size at this address. -/
theorem verifyFieldsIn {pk : List UInt8}
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk)) :
    VerifyFields m := by
  have table : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab
      m := ok.mapped (i := 53) rfl
  have record : RecordsMapped btcdAMD64OpcodesBase btcdAMD64Opcodes
      m := ok.records (i := 57) rfl
  exact ⟨(record.read 136 (by decide +kernel) 8 (by decide)).trans (by decide +kernel),
    (record.read 136 (by decide +kernel) 16 (by decide)).trans (by decide +kernel),
    readText (by decide +kernel) table 8 8 (by decide +kernel),
    ok.readField (i := 48) rfl⟩

/-- The original loader supplies the same reads on zero-filled memory. -/
theorem verifyFields {pk : List UInt8}
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true) :
    VerifyFields (DigestLayout.memory i count sig pk) :=
  verifyFieldsIn (.stock ok)

/-- Each opcode and type field is live outside the caller frame. -/
theorem VerifyFields.after {heap : Memory} (fields : VerifyFields m)
    (keep : Core.Heap.Preserved live old 296 m heap) : VerifyFields heap := by
  obtain ⟨a, b, c, d⟩ := fields
  refine ⟨Eq.trans ?_ a, Eq.trans ?_ b, Eq.trans ?_ c, Eq.trans ?_ d⟩
  all_goals apply keep
  all_goals first
    | apply high <;> decide +kernel
    | apply RV64.EngineWitness.separate <;> decide +kernel

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
