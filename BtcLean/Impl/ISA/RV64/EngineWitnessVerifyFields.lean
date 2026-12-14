import BtcLean.Impl.ISA.RV64.EngineWitnessEqualBitFrame
import BtcLean.Impl.ISA.VerifyMessage

/-!
  # The RV64 verification failure arguments

  The name header comes from the pinned 32-byte opcode record.
  The error interface table is linked. The object size at the
  descriptor address is supplied by the existing caller fixture.

  Checked claims:
  * The linked record names the fourteen-byte OP_EQUALVERIFY string.
  * Its two fragments spell the 21-byte failure description.
  * Live protected transfers keep the name and error type words.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The linked record names the pinned text. The linked interface
table names the descriptor whose size word is fixture data. -/
def VerifyFields (m : Memory) : Prop :=
  readLE m (record btcdRV64OpcodesBase 136 + 8) 8 = btcdRV64EqualVerifyNameBase ∧
  readLE m (record btcdRV64OpcodesBase 136 + 16) 8 = 14 ∧
  readLE m (btcdRV64ErrorITabBase + 8) 8 = errorType btcdRV64ErrorITab ∧
  readLE m (errorType btcdRV64ErrorITab) 8 = 24

/-- The linked opcode record and interface table lead to the same
addresses used in the selected caller's concrete layout. -/
theorem verifyFieldsIn {initial : Memory} {pk : List UInt8}
    (ok : Segment.Installed initial (DigestLayout.parts i count sig pk)) :
    VerifyFields initial := by
  have records : RecordsMapped btcdRV64OpcodesBase btcdRV64Opcodes
      initial := Segment.Installed.records (i := 57) ok rfl
  have table : Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab
      initial := Segment.Installed.mapped (i := 55) ok rfl
  exact ⟨(records.read 136 (by decide +kernel) 8 (by decide)).trans (by decide +kernel),
    (records.read 136 (by decide +kernel) 16 (by decide)).trans (by decide +kernel),
    Text.readText (by decide +kernel) table 8 8 (by decide +kernel),
    Segment.Installed.readField (i := 50) ok rfl⟩

/-- The original caller specializes this path to its initial memory. -/
theorem verifyFields {pk : List UInt8}
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true) :
    VerifyFields (DigestLayout.memory i count sig pk) :=
  verifyFieldsIn (.stock ok)

/-- Each required word lies in the protected region above the caller. -/
theorem VerifyFields.after (fields : VerifyFields m)
    (keep : Core.Heap.Preserved live old 296 m heap) : VerifyFields heap := by
  obtain ⟨a, b, c, d⟩ := fields
  refine ⟨Eq.trans ?_ a, Eq.trans ?_ b, Eq.trans ?_ c, Eq.trans ?_ d⟩
  all_goals apply keep
  all_goals first | apply high <;> decide +kernel | apply separate <;> decide +kernel

/-- Both string arguments at the actual linked concatstring2 call
have readable backing memory and yield the exact failure message. -/
def VerifyConcat (u a : State) : Prop :=
  CheckedTrace permissions u a ∧ a.pc = btcdRV64ConcatString2Base ∧
  a.regs 1 = btcdRV64AbstractVerifyBase + 106 ∧
  a.regs 2 = checkSP ∧ a.regs 27 = 0x6000 ∧ a.mem = u.mem ∧ a.regs 10 = 0 ∧
  a.regs 11 = btcdRV64EqualVerifyNameBase ∧ a.regs 12 = 14 ∧
  a.regs 13 = btcdRV64VerifyFailedBase ∧ a.regs 14 = 7 ∧
  Span permissions.readable (a.regs 11) (a.regs 12).toNat ∧
  Span permissions.readable (a.regs 13) (a.regs 14).toNat ∧
  Text.Mapped btcdRV64ConcatString2Base btcdRV64ConcatString2 a.mem ∧
  TextAccess permissions btcdRV64ConcatString2Base btcdRV64ConcatString2.size ∧
  message a.mem [(a.regs 11, a.regs 12), (a.regs 13, a.regs 14)] = VerifyMessage.bytes

/-- A mismatch follows the actual record pointer to the name header
and calls the string helper with both mapped fragments. -/
theorem CheckedBit.concat (bit : CheckedBit s out u) (failure : s.regs 10 = 0)
    (code : EqualCode u.mem) (fields : VerifyFields u.mem) :
    ∃ a, VerifyConcat u a := by
  obtain ⟨_, pc, top, thread, result, nil, _⟩ := id bit
  obtain ⟨a, run, start, link, sp, g, zero, ptr, len, suffix, width, mem⟩ :=
    verifyMismatch code.verify.1 code.verify.2.1 code.concatJump.1 code.concatJump.2.1
      top nil (result.trans failure) bit.saved.2.1 fields.1 fields.2.1
      ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      ⟨by decide, readable (by decide)⟩
  rw [← pc] at run
  refine ⟨a, run, start, link, sp, g.trans thread, mem, zero, ptr, len, suffix, width,
    ?_, ?_, mem.symm ▸ code.concat.1, code.concat.2.1, ?_⟩
  · rw [ptr, len]
    exact code.name.2.1
  · rw [suffix, width]
    exact code.suffix.2.1
  rw [mem, ptr, len, suffix, width]
  exact VerifyMessage.rv64 code.name.1 code.suffix.1


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
