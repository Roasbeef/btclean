import BtcLean.Impl.ISA.X86.EvalItemRun
import BtcLean.Impl.ISA.X86.EvalNumberStart
import BtcLean.Script.Spend.MultisigScript

/-!
  # The x86-64 singleton loop from EvalScript entry

  OP_0 allocates an empty element. A positive small integer allocates
  both one encoded byte and the element. The allocation paths meet at
  the checked loop using the same interpreter state as Script.evalState.

  Checked claims:
  * For a base script of at most 10,000 bytes starting with OP_0
    or OP_1 through OP_16 and followed only by OP_NOP, the linked
    interpreter returns the independent evaluator's result.
  * The trace retains the exact allocator calls, singleton bytes,
    operation count, optional status and caller frame on both exits.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (Token evalState step_smallNumber)
open BtcLean.Script.Interpreter (run_cons_of_read step_push)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {live : Word → Prop}
  {base low sp fs err ret canary data stop fresh : Word}
  {f : Flags} {n count : Nat} {op : UInt8} {response : State → Option State}

namespace Copy

private theorem nullBytes (fresh : Word) :
    ItemBytes fresh 0 0 [] = (fun heap => Output.Header heap fresh 0 0 0) := by
  funext heap
  exact propext ⟨fun h => h.1, fun h => ⟨h, fun i hi => by simp at hi⟩⟩

/-- With MINIMALDATA off, the one-allocation OP_0 path followed by
any number of OP_NOPs within the script size bound returns the result
of the base interpreter, including the operation count failure. -/
theorem returns_zeroRun (flags : Script.Flags) (checker : Script.SignatureChecker)
    (size : count + 1 ≤ 10000)
    (prog : Program p m base sp fs err canary ret r data stop (0 :: List.replicate count 97))
    (off : (r 2).truncate 32 &&& 64 = 0)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (separate : Eval.Outside err (r 9) (r 7) 24)
    (inputs : NopInputs p live m r base low sp err data
      (0 :: List.replicate count 97 : List UInt8).length)
    (runtime : StackCopy.Runtime p live response (base + 1094 + -0x677e6) (low + 16)
      ⟨base, r, f, m, fs⟩) :
    ∃ before after fresh,
      Via p live response (base + 1094) low fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧ StackMove.Allocation live p fresh ∧
      ItemOutcome live r m low sp fs err ret fresh 0 0 [] count
        (evalState flags .base checker 0 (0 :: List.replicate count 97) []) after := by
  obtain ⟨s, fresh, via, alloc, pc, tls, regs, frame, cursor, countSlot⟩ :=
    startNops (f := f) prog (by simpa using size) off reserved env empty separate
      inputs.reader runtime
  have site : ItemSite (ItemBytes fresh 0 0 []) p live r m base low sp fs err ret
      data stop fresh 0 s := by
    rw [nullBytes]
    exact ⟨pc, tls, regs, frame.toItem, cursor, countSlot⟩
  obtain ⟨before, after, path, dec, last, done⟩ :=
    site.returns_run flags checker prog reserved
      (by rw [nullBytes]; exact env.loopAccess reserved alloc) inputs
      (fun nz => ⟨(alloc.apart (reserved.status nz).1).flip, fun i hi => by simp at hi⟩)
  refine ⟨before, after, fresh, via.append path, dec, last, alloc, ?_⟩
  have token : Token.read 0 (List.replicate count 97) =
      some (⟨0, []⟩, List.replicate count 97) := rfl
  rw [evalState, ite_eq_right (by simp [Script.SigVersion.isPreTapscript]; omega),
    run_cons_of_read _ token, step_push (by decide) (by decide) rfl (by decide)]
  exact done

end Copy

namespace Numeric

/-- The two-allocation positive constant path and its OP_NOP suffix
return the result of the base interpreter and the original encoded
number, even if the count limit is reached before the script end. -/
theorem returns_numberRun (flags : Script.Flags) (checker : Script.SignatureChecker)
    (size : count + 1 ≤ 10000)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate count 97))
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low fs err canary n)
    (inputs : Copy.NopInputs p live m r base low sp err data (op :: List.replicate count 97).length)
    (runtime : Allocations p live response base low ⟨base, r, f, m, fs⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧ Number.Allocation live p buf ∧
      StackMove.Allocation (owned live buf) p fresh ∧
      Copy.ItemOutcome live r m low sp fs err ret fresh buf (buf + 1)
        (Script.ScriptNum.encode n) count
        (evalState flags .base checker 0 (op :: List.replicate count 97) []) after := by
  obtain ⟨s, buf, fresh, via, byte, alloc, site⟩ :=
    startNumber (f := f) prog (by simpa using size) pos bound opcode env inputs runtime
  have safe (nz : err ≠ 0) : DisjointRead err 4 fresh 24 ∧
      DisjointRead err 4 buf (Script.ScriptNum.encode n).length := by
    have span := (env.reserved.status nz).1
    rw [RV64.Eval.Numeric.encode_positive pos bound]
    exact ⟨(alloc.apart (span.mono (fun _ h => .inl h))).flip, (byte.apart span).flip⟩
  obtain ⟨before, after, path, dec, last, done⟩ :=
    site.returns_run flags checker prog env.reserved (env.loopAccess pos bound byte alloc)
      inputs safe
  refine ⟨before, after, buf, fresh, via.append path, dec, last, byte, alloc, ?_⟩
  have token := Script.Interpreter.Token.read_of_lt (op := op) (by omega) (List.replicate count 97)
  rw [evalState, ite_eq_right (by simp [Script.SigVersion.isPreTapscript]; omega),
    run_cons_of_read _ token, step_smallNumber (by omega) (by omega) rfl (by decide),
    show (op.toNat : Int) - 0x50 = n by omega]
  exact done

end Numeric

end BtcLean.Impl.ISA.X86.Eval
