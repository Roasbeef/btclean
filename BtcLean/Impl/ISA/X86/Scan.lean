import BtcLean.Impl.ISA.WithCalls
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.Scan

/-!
  # The linked x86-64 OP_SUCCESS loop

  The tokenizer starts at RSP + 8 before each call. CALL pushes the return
  address, so Next sees the tokenizer at its own RSP + 16. The invariant
  describes the heap immediately before CALL writes the return slot.

  Checked claims:
  * The loop admits the same external calls as its callee. Without
    external calls the result is an ordinary machine return.
  * Given the Next contract, the scanner loop returns the Lean result, pops
    the saved frame pointer and returns to the caller. The callee contract
    remains a separate obligation.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE store64 readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan

set_option maxRecDepth 8192

/-- The return consumes the stack frame, saved RBP and return address,
restores the goroutine and FS base and returns the Boolean in RAX. -/
def Returned (sp ra bp g fs : Word) (keep : Memory → Prop) (b : Bool) (s : State) : Prop :=
  s.pc = ra ∧ s.regs 4 = sp + 112 ∧ s.regs 5 = bp ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 0 = (if b then 1 else 0) ∧ keep s.mem

/-- Next starts with the pushed return address and receiver in RAX. It
must return to the scanner, preserving the caller's saved words, the
scanner image, the tables, the Go ABI zero vector and a predicate on
protected memory. -/
def NextWith (run : State → (State → Prop) → Prop) (sp ra bp g fs : Word)
    (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) : Prop :=
  ∀ (bytes : List UInt8) (r : Nat → Word) (f : Flags) (m : Memory),
    r 4 = sp - 8 → r 0 = sp + 8 → r 14 = g →
    r 46 = 0 → r 47 = 0 → ready bytes m →
    run ⟨btcdAMD64NextBase, r, f, store64 m (sp - 8) (btcdAMD64ScanBase + 95), fs⟩
      (fun t => t.pc = btcdAMD64ScanBase + 95 ∧ t.regs 4 = sp ∧ t.regs 14 = g ∧
        t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
        readLE t.mem (sp + 96) 8 = bp ∧ readLE t.mem (sp + 104) 8 = ra ∧
        keep t.mem ∧ Mapped btcdAMD64ScanBase btcdAMD64Scan t.mem ∧
        LiveTables t.mem btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase ∧
        Report ready bytes t.mem (sp + 48) btcdAMD64OpcodesBase ((t.regs 0).truncate 8))

/-- The instruction-only contract for the linked Next call. -/
def NextReturns (sp ra bp g fs : Word) (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) : Prop :=
  NextWith Finishes sp ra bp g fs ready keep

/-- A callee proved without external steps also satisfies the contract
when an external relation is available. -/
theorem NextReturns.run {call : State → State → Prop} {sp ra bp g fs : Word}
    {ready : List UInt8 → Memory → Prop} {keep : Memory → Prop}
    (next : NextReturns sp ra bp g fs ready keep) :
    NextWith (Run call) sp ra bp g fs ready keep := by
  intro bs r f m stack receiver thread low high h
  exact run_of_finishes (next bs r f m stack receiver thread low high h)

/-- A fetched scanner prefix may precede a run with a callee contract. -/
theorem via {s : State} {call : State → State → Prop} {post : State → Prop}
    (start : Arrives s (fun t => Run call t post)) : Run call s post := by
  obtain ⟨t, path, rest⟩ := start
  exact WithCalls.prepend (Through.native path) rest

private def Iteration (call : State → State → Prop) (sp ra bp g fs : Word)
    (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) (bytes : List UInt8) (b : Bool) : Prop :=
  ∀ (r : Nat → Word) (f : Flags) (m : Memory), Mapped btcdAMD64ScanBase btcdAMD64Scan m →
    r 4 = sp → r 2 = sp + 8 → r 14 = g → r 46 = 0 → r 47 = 0 → ready bytes m →
    Run call ⟨btcdAMD64ScanBase + 87, r, f, m, fs⟩ (Returned sp ra bp g fs keep b)

private theorem zero_add (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem add_zero (w : Word) : w + 0 = w := BitVec.add_zero w

private theorem flagsAddress (v : Word) :
    btcdAMD64ScanBase + (100#64 + (5#64 + (3#64 + (7#64 + (0x7ba42d + v))))) =
      btcdAMD64SuccessBase + v := by
  simp only [← BitVec.add_assoc]
  rfl

/-- The loop returns the Lean scan verdict with the same external relation
as the callee. All scanner instructions and the final RET are fetched. -/
theorem loop_with_calls {call : State → State → Prop} (sp ra bp g fs : Word)
    (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) (next : NextWith (Run call) sp ra bp g fs ready keep)
    (bytes : List UInt8) (r : Nat → Word) (f : Flags) (m : Memory)
    (mapped : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (stack : r 4 = sp) (arg : r 2 = sp + 8) (goroutine : r 14 = g)
    (low : r 46 = 0) (high : r 47 = 0) (init : ready bytes m) :
    Run call ⟨btcdAMD64ScanBase + 87, r, f, m, fs⟩
      (Returned sp ra bp g fs keep (found bytes)) := by
  suffices loop : ∀ bs, Iteration call sp ra bp g fs ready keep bs (found bs) from
    loop bytes r f m mapped stack arg goroutine low high init
  apply induction_on_tokens
  intro bs b cont regs flags mem code hs ha hg lo hi ok
  apply via
  x86_block code
  rw [hs]
  refine ⟨_, .refl, ?_⟩
  let args := put (put regs 0 (regs 2)) 4 (sp - 8)
  obtain ⟨before, ⟨pc, cur, cc, heap, base⟩, path, _, ret, rfl, stack', g', rfl, lo', hi',
    bp', ra',
    frame, mapped', live, report⟩ := next bs args flags mem rfl ha hg lo hi ok
  apply WithCalls.prepend (path.tail (.inl ret))
  change cur 4 = sp at stack'
  change cur 14 = g at g'
  change readLE heap (sp + 96) 8 = bp at bp'
  change readLE heap (sp + 104) 8 = ra at ra'
  change Mapped btcdAMD64ScanBase btcdAMD64Scan heap at mapped'
  change Report ready bs heap (sp + 48) btcdAMD64OpcodesBase ((cur 0).truncate 8) at report
  apply via
  x86_block mapped'
  unfold Report at report
  cases dec : BtcLean.Impl.ISA.Scan.read bs with
  | none =>
    rw [dec] at cont report
    change b = false at cont
    subst b
    change (cur 0).truncate 8 = 0 at report
    rw [report, ite_eq_left (by decide)]
    refine ⟨_, .refl, run_of_finishes ?_⟩
    x86_block mapped'
    rw [stack']
    exact ⟨ra', rfl, bp', g', rfl, rfl, frame⟩
  | some data =>
    obtain ⟨t, rest⟩ := data
    rw [dec] at cont report
    obtain ⟨yes, ptr, more⟩ := report
    rw [yes, ite_eq_right (by decide)]
    x86_block mapped'
    obtain ⟨opcode, _, hit⟩ := live.2 t.opcode
    change heap _ = _ at opcode hit
    simp only [zero_add, add_zero, stack', ptr, flagsAddress, readByte, opcode, hit]
    change (if Script.isOpSuccess t.opcode then b = true else
      Iteration call sp ra bp g base ready keep rest b) at cont
    by_cases foundOp : Script.isOpSuccess t.opcode = true
    · rw [ite_eq_left foundOp] at cont
      subst b
      rw [ite_eq_left foundOp, ite_eq_right (by decide)]
      refine ⟨_, .refl, run_of_finishes ?_⟩
      x86_block mapped'
      rw [stack']
      exact ⟨ra', rfl, bp', g', rfl, rfl, frame⟩
    · rw [ite_eq_right foundOp] at cont
      rw [ite_eq_right foundOp, ite_eq_left (by decide)]
      x86_block mapped' 87
      refine ⟨_, .refl, ?_⟩
      exact cont _ _ _ mapped' stack' (by simp [put_apply, stack']) g' lo' hi' more

/-- At the loop header with any represented suffix, the scanner returns
true exactly when the Lean scan finds an OP_SUCCESS opcode, provided each
Next call satisfies its linked return contract. -/
theorem loop_of_next (sp ra bp g fs : Word) (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) (next : NextReturns sp ra bp g fs ready keep)
    (bytes : List UInt8) (r : Nat → Word) (f : Flags) (m : Memory)
    (mapped : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (stack : r 4 = sp) (arg : r 2 = sp + 8) (goroutine : r 14 = g)
    (low : r 46 = 0) (high : r 47 = 0) (init : ready bytes m) :
    Finishes ⟨btcdAMD64ScanBase + 87, r, f, m, fs⟩
      (Returned sp ra bp g fs keep (found bytes)) := by
  apply run_closed.mp
  exact loop_with_calls sp ra bp g fs ready keep
    next.run bytes r f m mapped stack arg goroutine low high init

end BtcLean.Impl.ISA.X86.Scan
