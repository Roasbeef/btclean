import BtcLean.Impl.ISA.RV64.EngineWitnessEqualKept
import BtcLean.Impl.ISA.RV64.ExecuteEqualLeave

/-!
  # Forwarding RV64 EQUALVERIFY to Step

  Checked claims:
  * The checked dispatcher and executeOpcode return to Step +214
    with the handler's two words.
  * The return retains the original receiver and its three callers.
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

variable {y : State}

variable {stringScratch boxScratch : Memory}

variable {result final : State}


/-- Both checked returns forward the handler's pair of words to
Step, preserving memory and the original caller slots. -/
def EqualReturns (y result : State) : Prop :=
  (∃ x, Returns permissions y (· = x) ∧ x.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
    Returns permissions x (· = result)) ∧
  result.pc = btcdRV64EngineStepBase + 214 ∧ result.regs 2 = base old ∧
  result.regs 27 = 0x6000 ∧ result.mem = y.mem ∧ result.regs 10 = y.regs 10 ∧
  result.regs 11 = y.regs 11 ∧ SavedCalls result.mem (base old) (window 0) 0x5000

/-- Either return path reaches the same Step continuation via
both linked epilogues, with the original caller frame intact. -/
theorem VerifiedEqual.leaveFrom {init : Nat → Word}
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (call : EqualCallFrom m init sig h signature key w v)
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)) :
    ∃ result, EqualReturns y result := by
  have code := dispatch.after done.kept
  have outer := method.after done.kept
  have links := done.linksFrom call
  obtain ⟨pc, sp, thread, _⟩ := done.result.returned
  obtain ⟨d, x, first, ret, step, caller, ptr, tg, same, left, right⟩ :=
    leaveEqualDispatch code.1 code.2.1 sp links.1 (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at first
  obtain ⟨e, z, last, endAt, exit, resume, top, g, mem, tag, obj⟩ :=
    leaveOpcode (r := x.regs) (m := x.mem) (sp := dispatchBase old + 104)
      (same.symm ▸ outer.1) outer.2.1 ptr (same.symm ▸ links.2)
      (by decide) ⟨by decide, readable (by decide)⟩
  rw [← caller] at last
  refine ⟨z, ⟨x, ⟨d, x, first, ret, step, rfl⟩, caller, e, z, last, endAt, exit, rfl⟩,
    resume, top, g.trans (tg.trans thread), mem.trans same, tag.trans left,
    obj.trans right, ?_⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := call
  rw [mem, same]
  simp (disch := decide) only [SavedCalls, done.higher.read]
  exact entry.2.2.calls

/-- The clear-flags path returns to Step through both linked epilogues. -/
theorem VerifiedEqual.leave
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (call : EqualCall m i sig h signature key w v)
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)) :
    ∃ result, EqualReturns y result :=
  VerifiedEqual.leaveFrom done call dispatch method

/-- A match returns a nil error. A mismatch returns a concrete
object with the actual copied code and complete message bytes. -/
theorem EqualReturns.value (run : EqualReturns y result)
    (done : VerifyResult stringScratch boxScratch h key u y) :
    if Hash160.hash160 key.data = h then result.regs 10 = 0 ∧ result.regs 11 = 0
    else result.regs 10 = btcdRV64ErrorITabBase ∧ result.regs 11 = window 5 ∧
      ErrorAt result.mem (result.regs 11) 21 (window 6) 21 ∧
      stringBytes result.mem (window 6) 21 = VerifyMessage.bytes := by
  obtain ⟨_, _, _, _, mem, tag, obj, _⟩ := run
  rw [mem, tag, obj]
  have pair := done.returned.2.2.2
  split at pair
  next yes => rw [ite_eq_left yes]; exact pair
  next no =>
    rw [ite_eq_right no]
    rcases done with ⟨bad, _⟩ | ⟨_, _, err, bytes⟩
    · exact absurd bad no
    exact ⟨pair.1, pair.2, pair.2.symm ▸ err, bytes⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
