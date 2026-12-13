import BtcLean.Impl.ISA.WithCalls
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.Scan

/-!
  # The linked RV64 OP_SUCCESS loop

  The scanner keeps the tokenizer at SP + 16. Its call to Next returns
  to the low-byte test at offset 112. The loop invariant associates a
  script suffix with memory at that call. The callee must establish a
  finite machine return for each such state.

  Checked claims:
  * The loop admits the same external calls as its callee. Without
    external calls the result is an ordinary machine return.
  * Given the Next contract, the scanner loop returns the result of
    OpSuccessScan.scan, unwinds its frame and preserves the caller's memory
    predicate. The contract remains a separate obligation.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- PC, stack, return register, goroutine, verdict and protected memory at exit. -/
def Returned (sp ra g : Word) (keep : Memory → Prop) (b : Bool) (s : State) : Prop :=
  s.pc = ra ∧ s.regs 2 = sp + 104 ∧ s.regs 1 = ra ∧ s.regs 27 = g ∧
  s.regs 10 = (if b then 1 else 0) ∧ keep s.mem

/-- Next must retire a return to the scanner, preserving its frame, the
mapped scanner and the live tables. The token report observes just the
low result byte, selected record and remaining bytes. -/
def NextWith (run : State → (State → Prop) → Prop) (sp ra g : Word)
    (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) : Prop :=
  ∀ (bytes : List UInt8) (r : Nat → Word) (m : Memory),
    r 1 = btcdRV64ScanBase + 112 → r 2 = sp → r 10 = sp + 16 → r 27 = g →
    ready bytes m →
    run ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ScanBase + 112 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧
      readLE t.mem sp 8 = ra ∧ keep t.mem ∧ Text.Mapped btcdRV64ScanBase btcdRV64Scan t.mem ∧
      LiveTables t.mem btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase ∧
      Report ready bytes t.mem (sp + 56) btcdRV64OpcodesBase ((t.regs 10).truncate 8))

private theorem mask (x : Word) : x &&& 255 = (x.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- The instruction-only contract for the linked Next call. -/
def NextReturns (sp ra g : Word) (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) : Prop :=
  NextWith Finishes sp ra g ready keep

/-- A callee proved without external steps also satisfies the contract
when an external relation is available. -/
theorem NextReturns.run {call : State → State → Prop} {sp ra g : Word}
    {ready : List UInt8 → Memory → Prop} {keep : Memory → Prop}
    (next : NextReturns sp ra g ready keep) :
    NextWith (Run call) sp ra g ready keep := by
  intro bs r m link stack receiver thread h
  exact run_of_finishes (next bs r m link stack receiver thread h)

/-- A fetched scanner prefix may precede a run with a callee contract. -/
theorem via {s : State} {call : State → State → Prop} {post : State → Prop}
    (start : Arrives s (fun t => Run call t post)) : Run call s post := by
  obtain ⟨t, path, rest⟩ := start
  exact WithCalls.prepend (Through.native path) rest

private def Iteration (call : State → State → Prop) (sp ra g : Word)
    (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) (bytes : List UInt8) (b : Bool) : Prop :=
  ∀ (r : Nat → Word) (m : Memory), Text.Mapped btcdRV64ScanBase btcdRV64Scan m →
    r 2 = sp → r 5 = sp + 16 → r 27 = g → ready bytes m →
    Run call ⟨btcdRV64ScanBase + 106, r, m⟩ (Returned sp ra g keep b)

/-- The loop returns the Lean scan verdict with the same external relation
as the callee. All scanner instructions and the final RET are fetched. -/
theorem loop_with_calls {call : State → State → Prop} (sp ra g : Word)
    (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) (aligned : ra &&& ~~~1 = ra)
    (next : NextWith (Run call) sp ra g ready keep) (bytes : List UInt8)
    (r : Nat → Word) (m : Memory) (mapped : Text.Mapped btcdRV64ScanBase btcdRV64Scan m)
    (stack : r 2 = sp) (arg : r 5 = sp + 16) (goroutine : r 27 = g) (init : ready bytes m) :
    Run call ⟨btcdRV64ScanBase + 106, r, m⟩ (Returned sp ra g keep (found bytes)) := by
  suffices loop : ∀ bs, Iteration call sp ra g ready keep bs (found bs) from
    loop bytes r m mapped stack arg goroutine init
  apply induction_on_tokens
  intro bs b cont regs mem code hs ha hg ok
  apply via
  rv_block code
  refine ⟨_, .refl, ?_⟩
  let args := put (put regs 10 (regs 5)) 1 (btcdRV64ScanBase + 112)
  obtain ⟨before, ⟨pc, cur, heap⟩, path, _, ret, rfl, stack', g', saved, frame,
    mapped', live, report⟩ := next bs args mem rfl hs ha hg ok
  apply WithCalls.prepend (path.tail (.inl ret))
  change cur 2 = sp at stack'
  change cur 27 = g at g'
  change readLE heap sp 8 = ra at saved
  change Text.Mapped btcdRV64ScanBase btcdRV64Scan heap at mapped'
  change Report ready bs heap (sp + 56) btcdRV64OpcodesBase ((cur 10).truncate 8) at report
  apply via
  rv_block mapped'
  rw [mask]
  unfold Report at report
  cases dec : BtcLean.Impl.ISA.Scan.read bs with
  | none =>
    rw [dec] at cont report
    change b = false at cont
    subst b
    change (cur 10).truncate 8 = 0 at report
    rw [report, ite_eq_left (by decide)]
    refine ⟨_, .refl, run_of_finishes ?_⟩
    rv_block mapped'
    rw [stack', saved, aligned]
    exact ⟨rfl, rfl, rfl, g', rfl, frame⟩
  | some data =>
    obtain ⟨t, rest⟩ := data
    rw [dec] at cont report
    obtain ⟨yes, ptr, more⟩ := report
    rw [yes, ite_eq_right (by decide)]
    rv_block mapped'
    have addr : btcdRV64ScanBase + (120#64 + (2#64 + (4#64 + (0x746000 + (-1774))))) =
        btcdRV64SuccessBase := by decide
    obtain ⟨opcode, _, hit⟩ := live.2 t.opcode
    change heap _ = _ at opcode hit
    rw [stack', ptr, addr, readByte heap (record _ _), opcode,
      BitVec.add_comm _ btcdRV64SuccessBase, readByte, hit]
    change (if Script.isOpSuccess t.opcode then b = true else
      Iteration call sp ra g ready keep rest b) at cont
    by_cases foundOp : Script.isOpSuccess t.opcode = true
    · rw [ite_eq_left foundOp] at cont
      subst b
      rw [ite_eq_left foundOp, ite_eq_right (by decide)]
      refine ⟨_, .refl, run_of_finishes ?_⟩
      rv_block mapped'
      rw [stack', saved, aligned]
      exact ⟨rfl, rfl, rfl, g', rfl, frame⟩
    · rw [ite_eq_right foundOp] at cont
      rw [ite_eq_right foundOp, ite_eq_left (by decide)]
      rv_block mapped' 106
      refine ⟨_, .refl, ?_⟩
      exact cont _ _ mapped' stack' (by simp [put_apply, stack']) g' more

/-- Starting at the loop header with any represented suffix, the scanner
returns true exactly when the Lean scan finds an OP_SUCCESS opcode, provided
each Next call satisfies its linked return contract. -/
theorem loop_of_next (sp ra g : Word) (ready : List UInt8 → Memory → Prop)
    (keep : Memory → Prop) (aligned : ra &&& ~~~1 = ra)
    (next : NextReturns sp ra g ready keep) (bytes : List UInt8)
    (r : Nat → Word) (m : Memory) (mapped : Text.Mapped btcdRV64ScanBase btcdRV64Scan m)
    (stack : r 2 = sp) (arg : r 5 = sp + 16) (goroutine : r 27 = g) (init : ready bytes m) :
    Finishes ⟨btcdRV64ScanBase + 106, r, m⟩ (Returned sp ra g keep (found bytes)) := by
  apply run_closed.mp
  exact loop_with_calls sp ra g ready keep aligned next.run
    bytes r m mapped stack arg goroutine init

end BtcLean.Impl.ISA.RV64.Scan
