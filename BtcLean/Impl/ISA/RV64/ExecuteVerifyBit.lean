import BtcLean.Impl.ISA.RV64.ExecuteEqualVerify

/-!
  # Verifying the returned equality bit on RV64

  Checked claims:
  * A matching digest takes the checked nil return from abstractVerify.
  * A mismatch loads the actual opcode name and calls concatstring2
    with the linked suffix and nil scratch argument.
  * The enclosing wrapper passes the returned error to its caller.
-/
namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}


/-- A true comparison returns a nil error to the waiting wrapper. -/
theorem verifyMatch (mapped : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (ex : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (top : r 2 = sp) (nil : r 11 = 0) (yes : r 10 = 1)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64AbstractVerifyBase + 54, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

variable {op ptr len : Word}

/-- A false comparison loads the name from the saved opcode record
and calls runtime.concatstring2 with its two actual string headers. -/
theorem verifyMismatch (mapped : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (ex : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (jump : Mapped btcdRV64ConcatString2TrampolineBase btcdRV64ConcatString2Trampoline m)
    (jumpEx : TextAccess p btcdRV64ConcatString2TrampolineBase btcdRV64ConcatString2Trampoline.size)
    (top : r 2 = sp) (nil : r 11 = 0) (no : r 10 = 0)
    (saved : readLE m (sp + 80) 8 = op) (name : readLE m (op + 8) 8 = ptr)
    (size : readLE m (op + 16) 8 = len)
    (read : DataAccess p.readable (sp + 80) 8)
    (first : DataAccess p.readable (op + 8) 8) (second : DataAccess p.readable (op + 16) 8) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase + 54, r, m⟩ (fun t =>
      t.pc = btcdRV64ConcatString2Base ∧ t.regs 1 = btcdRV64AbstractVerifyBase + 106 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = ptr ∧
      t.regs 12 = len ∧ t.regs 13 = btcdRV64VerifyFailedBase ∧ t.regs 14 = 7 ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved, name, size]
  refine ⟨read, first, second, ?_⟩
  change CheckedArrives p ⟨btcdRV64ConcatString2TrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The wrapper restores the saved dispatcher link and preserves
the exact pair of error words from the verification helper. -/
theorem leaveVerify
    (mapped : Mapped btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify m)
    (ex : TextAccess p btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64OpcodeEqualVerifyBase + 68, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩


end BtcLean.Impl.ISA.RV64.Execute
