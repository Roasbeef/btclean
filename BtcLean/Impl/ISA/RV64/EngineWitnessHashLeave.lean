import BtcLean.Impl.ISA.RV64.ExecuteHashLeave
import BtcLean.Impl.ISA.RV64.EngineWitnessHashKept

/-!
  # Three RV64 returns from the published digest

  Checked claims:
  * Each of opcodeHash160, dispatchOpcode and executeOpcode returns
    through its checked link with a nil error and unchanged memory.
  * Step resumes at +214 with its original stack and goroutine.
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

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q : State} {x : Word}


/-- A receiver or Step slot above the scratch interval is unchanged
if it misses the main stack depth and lies below the stack array. -/
theorem HashKept.read (kept : HashKept m heap) (x : Word) (n : Nat)
    (lo : 0x7000 + hashScratch ≤ x.toNat)
    (hi : x.toNat + n ≤ (window 2).toNat)
    (miss : x.toNat + n ≤ (window 0 + 296).toNat ∨ (window 0 + 296).toNat + 8 ≤ x.toNat) :
    readLE heap x n = readLE m x n :=
  kept x n (priorSpan hi) (separate (by decide) (hi.trans (by decide)) (.inl lo))
    (separate (by decide) (hi.trans (by decide)) (Or.symm miss))

/-- The actual returns, including the intermediate saved destinations,
restore the caller SP without any memory changes. -/
def HashReturns (c result : State) : Prop :=
  (∃ x y, Returns permissions c (· = x) ∧ x.pc = btcdRV64DispatchOpcodeBase + 2710 ∧
    Returns permissions x (· = y) ∧ y.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
    Returns permissions y (· = result)) ∧
  result.pc = btcdRV64EngineStepBase + 214 ∧ result.regs 2 = base old ∧
    result.regs 27 = 0x6000 ∧ result.regs 10 = 0 ∧ result.regs 11 = 0 ∧ result.mem = c.mem

/-- After publication the checked handler and dispatcher restore their
callers, then executeOpcode reloads the preserved Step continuation. -/
theorem PlacedHash.leave (place : PlacedHash b c)
    (stack : PublishedStack m c.mem sig signature key)
    (handler : Loaded live old m btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (saved : readLE c.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214) :
    ∃ result, HashReturns c result := by
  have code := handler.after stack.kept
  have jump := dispatch.after stack.kept
  have outer := method.after stack.kept
  obtain ⟨_, pc, sp, thread, _⟩ := place
  obtain ⟨a, x, run, ret, step, link, rsp, tp, mem, left, right⟩ :=
    leaveHashHandler code.1 code.2.1 sp stack.links.1 (by decide)
      ⟨by decide, readable (by decide)⟩
  rw [← pc] at run
  obtain ⟨d, y, again, back, next, caller, ptr, tg, same, nil, val⟩ :=
    leaveHashDispatch (r := x.regs) (m := x.mem) (sp := dispatchBase old)
      (mem.symm ▸ jump.1) jump.2.1 rsp (mem.symm ▸ stack.links.2.1)
      (by decide) ⟨by decide, readable (by decide)⟩
  rw [← link] at again
  have unchanged := same.trans mem
  obtain ⟨e, z, last, endAt, done, resume, top, g, endMem, z₀, z₁⟩ :=
    leaveOpcode (r := y.regs) (m := y.mem) (sp := dispatchBase old + 104)
      (unchanged.symm ▸ outer.1) outer.2.1 ptr (unchanged.symm ▸ saved)
      (by decide) ⟨by decide, readable (by decide)⟩
  rw [← caller] at last
  exact ⟨z, ⟨x, y, ⟨a, x, run, ret, step, rfl⟩, link, ⟨d, y, again, back, next, rfl⟩,
    caller, e, z, last, endAt, done, rfl⟩, resume, top,
    g.trans (tg.trans (tp.trans thread)), z₀.trans (nil.trans left), z₁.trans (val.trans right),
    endMem.trans unchanged⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
