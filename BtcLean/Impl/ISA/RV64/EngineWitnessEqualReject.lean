import BtcLean.Impl.ISA.RV64.EngineWitnessEqualLeave

/-!
  # The RV64 Execute rejection on a key hash mismatch

  Checked claims:
  * Step and the execution loop forward the copied error through
    their actual returns.
  * Execute returns error 21 to its caller with all message bytes
    and the linked interface table intact.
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


/-- The original Execute caller receives error 21 via the Step,
loop and wrapper RETs. The failure message and both earlier stack
items remain intact because the epilogues do not write memory. -/
def EqualRejected (m : Memory) (result final : State) : Prop :=
  (∃ a b, Returns permissions result (· = a) ∧ a.pc = btcdRV64ExecuteLoopBase + 40 ∧
    Returns permissions a (· = b) ∧ b.pc = btcdRV64ExecuteBase + 60 ∧
    Returns permissions b (· = final)) ∧
  final.pc = 0x5000 ∧ final.regs 2 = old + 200 ∧ final.regs 27 = 0x6000 ∧
  final.regs 10 = btcdRV64ErrorITabBase ∧ final.regs 11 = window 5 ∧
  (final.regs 10 == 0) = false ∧
  Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab final.mem ∧
  ErrorAt final.mem (final.regs 11) 21 (window 6) 21 ∧
  stringBytes final.mem (window 6) 21 = VerifyMessage.bytes ∧
  final.mem = result.mem ∧ Core.Heap.Preserved live old 296 m final.mem

/-- A mismatch follows the actual error branches back to Execute's
saved caller, with the same interface object and all message bytes. -/
theorem EqualReturns.reject (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (different : Hash160.hash160 key.data ≠ h) (images : Images permissions live old m)
    (table : Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab m) :
    ∃ final, EqualRejected m result final := by
  have value := run.value done.result
  rw [ite_eq_right different] at value
  obtain ⟨fail, ptr, err, bytes⟩ := value
  obtain ⟨_, pc, top, thread, mem, _, _, link, next, _, saved, _⟩ := run
  have kept := done.kept
  rw [← mem] at kept
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  obtain ⟨p, a, first, ret, step, dest, sp, g, heap, tag, obj⟩ :=
    leaveStepError method.1 method.2.1 fail top (by simpa using link) (by decide)
      ⟨by decide, readable (by decide)⟩
  rw [← pc] at first
  obtain ⟨q, b, second, last, exit, entry, stack, tg, same, tab, data⟩ :=
    leaveLoopError (m := a.mem) (heap.symm ▸ loop.1) loop.2.1 tag sp (heap.symm ▸ next)
      (by decide) ⟨by decide, readable (by decide)⟩
  change a.pc = btcdRV64ExecuteLoopBase + 40 at dest
  rw [← dest] at second
  have stable := same.trans heap
  obtain ⟨r, final, wrapperPath, decoded, back, addr, rsp, tp, endMem, left, right⟩ :=
    leaveWrapper (m := b.mem) (stable.symm ▸ wrapper.1) wrapper.2.1 stack
      (stable.symm ▸ saved) (by decide) ⟨by decide, readable (by decide)⟩
  change b.pc = btcdRV64ExecuteBase + 60 at entry
  rw [← entry] at wrapperPath
  have returned := endMem.trans stable
  have errorTable := left.trans tab
  have reference := right.trans (data.trans obj)
  refine ⟨final, ⟨a, b, ⟨p, a, first, ret, step, rfl⟩, dest, ⟨q, b, second, last, exit, rfl⟩,
    entry, r, final, wrapperPath, decoded, back, rfl⟩, addr, rsp,
    tp.trans (tg.trans (g.trans thread)), errorTable, reference.trans ptr,
    ?_, ?_, ?_, ?_, returned, returned.symm ▸ kept⟩
  · rw [errorTable]; decide
  · rw [returned]
    exact kept.mapped (high (by decide) (by decide +kernel))
      (separate (by decide) (by decide +kernel) (by decide)) table
  · rw [returned, reference]
    exact err
  rw [returned]
  exact bytes

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
