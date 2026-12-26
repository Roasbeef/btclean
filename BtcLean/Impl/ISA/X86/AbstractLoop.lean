import BtcLean.Impl.ISA.LoopVerify
import BtcLean.Impl.ISA.X86.AbstractRun
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # OP_VERIFY in btcd's x86-64 script loop

  The dispatcher calls abstractVerify with the record of OP_VERIFY and the error
  code 20.

  Checked claims:
  * With any opcode record and any error code, the call removes a true item and
    fails for a false item or an empty stack.
  * For OP_VERIFY this is what the Script rule says.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Script (castToBool)

/-- The arguments of abstractVerify: the opcode record, the engine and the code
of the error. -/
def verifyArgs (code : Word) : Args := fun vm op _ r => r 0 = op ∧ r 3 = vm ∧ r 1 = code

variable {j : Job} {lib : Library} {d : Nat}

/-- abstractVerify removes a true item, for every opcode record and every error
code. -/
theorem verify_stack {op : UInt8} {value : Word}
    (code : ∀ (v : Visit) m, j.extra v.I m → VerifyNeeds j.p lib j.H d v.I m)
    (named : ∀ (v : Visit) m, j.extra v.I m → Named j.p v.I m (record btcdAMD64OpcodesBase op))
    (deep : 256 + d ≤ j.need ∧ 320 ≤ j.need)
    (fee : ∀ (v : Visit) m, j.extra v.I m → j.H.charge ((readLE m
      (record btcdAMD64OpcodesBase op + 16) 8).toNat + 7) + j.H.charge 24 ≤ j.fee) :
    StackRuns j lib btcdAMD64AbstractVerifyBase (verifyArgs value) op verifyRule := by
  intro v s eq e
  have extra := e.given.extra
  obtain ⟨items, o⟩ := e.opened (n := 24) (code v _ extra).code (by decide)
  have ⟨r0, r3, r1⟩ := e.args
  rw [eq] at r0
  refine (AbstractVerify.verify_run o.enter (code v _ extra) (by rw [r0]; exact named v _ extra)
    deep (by rw [r3]) (by
      rw [r3]
      simpa using e.given.holds.engine.read.field 0 1 (by decide))
    o.owned o.holds (fun x mem => o.stack.2.2.2 x mem) (by rw [r0]; exact fee v _ extra)
    o.room).mono fun t ⟨back, out, spent⟩ =>
      ⟨back, ?_⟩
  rw [e.run.stack] at spent
  rw [o.bytes]
  refine e.given.moved (r := verified items) (n := 24) o.stack (verified_rule _ _)
    (fun _ => verified_mem) (by decide) le_rfl ⟨⟨spent.grown, spent.kept⟩, ?_⟩
  cases items with
  | nil => exact out.ne_nil
  | cons x rest =>
    by_cases value : castToBool x.bytes
    · rw [AbstractVerify.Outcome, ite_eq_left value] at out
      rw [verified, ite_eq_left value]
      exact ⟨out.1, out.2.2⟩
    rw [AbstractVerify.Outcome, ite_eq_right value] at out
    rw [verified, ite_eq_right value, out.1]
    change btcdAMD64ErrorITabBase ≠ 0
    decide

/-- abstractVerify does what the rule of OP_VERIFY says. -/
theorem verify_runs (code : ∀ (v : Visit) m, j.extra v.I m → VerifyNeeds j.p lib j.H d v.I m)
    (named : ∀ (v : Visit) m, j.extra v.I m → Named j.p v.I m (record btcdAMD64OpcodesBase 105))
    (deep : 256 + d ≤ j.need ∧ 320 ≤ j.need)
    (fee : ∀ (v : Visit) m, j.extra v.I m → j.H.charge ((readLE m
      (record btcdAMD64OpcodesBase 105 + 16) 8).toNat + 7) + j.H.charge 24 ≤ j.fee) :
    Handles j lib btcdAMD64AbstractVerifyBase (verifyArgs 20) 105 :=
  (verify_stack code named deep fee).runs (verify_rule _)

end BtcLean.Impl.ISA.X86.Loop
