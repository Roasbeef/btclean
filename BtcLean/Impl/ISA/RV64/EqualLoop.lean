import BtcLean.Impl.ISA.LoopEqualSteps
import BtcLean.Impl.ISA.LoopSize
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.EqualRun
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.MethodEntry

/-!
  # OP_EQUAL and OP_EQUALVERIFY in btcd's RV64 script loop

  OP_EQUALVERIFY has the same code as OP_CHECKSIGVERIFY, apart from the function
  that it calls first and the code of its error.

  Checked claims:
  * btcd's functions for OP_EQUAL and OP_EQUALVERIFY do what the Script rules
    say. This includes a stack with fewer than two items, and for OP_EQUALVERIFY
    two items that differ.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.CheckVerify
open BtcLean.Impl.ISA.RV64.Method
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (equal)

variable {j : Job} {lib : Library} {op : UInt8} {d fee : Nat}

/-- opcodeEqual follows the rule of OP_EQUAL, whatever opcode calls it. -/
theorem equal_follows (deep : 312 ≤ j.need ∧ 120 + d ≤ j.need)
    (enough : j.H.charge 24 ≤ j.fee ∧ j.H.charge 1 ≤ j.fee)
    (needs : ∀ (v : Visit) m, j.extra v.I m → EqualNeeds j.p lib j.H d v.I m) :
    StackRuns j lib btcdRV64OpcodeEqualBase opcodeArgs op equalRule := by
  intro v s name e
  have g := e.given
  have needs := needs v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) needs.code (by decide)
  have first : Span j.p.readable j.pl.vm 1 := by
    simpa using g.holds.engine.read.field 0 1 (by decide)
  refine (EqualOp.equal_run (G := ground j v s.mem) o.enter needs deep e.thread e.args.2.2.2.2
    first o.owned o.holds o.stack.2.2.2 enough o.room v.data.bytes).mono
    fun t ⟨back, answer, spent⟩ => ⟨back, ?_⟩
  rw [e.stack] at spent
  rw [o.bytes]
  exact g.answered answer le_rfl le_rfl spent

/-- btcd's OP_EQUAL. -/
theorem equal_runs (deep : 312 ≤ j.need ∧ 120 + d ≤ j.need)
    (enough : j.H.charge 24 ≤ j.fee ∧ j.H.charge 1 ≤ j.fee)
    (needs : ∀ (v : Visit) m, j.extra v.I m → EqualNeeds j.p lib j.H d v.I m) :
    Runs j lib btcdRV64OpcodeEqualBase opcodeArgs 135 :=
  (equal_follows deep enough needs).runs (equal_rule _)

/-- The code of OP_EQUALVERIFY. -/
theorem equalVerify_wraps : Wraps btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualBase
    btcdRV64OpcodeEqualVerify 21 := by
  rvWrapper

/-- btcd's OP_EQUALVERIFY. The fee covers the answer or the error of the
comparison, and then the error of abstractVerify. -/
theorem equal_verify_runs (deep : 312 ≤ j.need ∧ 120 + d ≤ j.need)
    (enough : j.H.charge 24 ≤ j.fee ∧ j.H.charge 1 ≤ j.fee)
    (needs : ∀ (v : Visit) m, j.extra v.I m → EqualNeeds j.p lib j.H d v.I m)
    (code : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64OpcodeEqualVerifyBase, btcdRV64OpcodeEqualVerify))
    (verify : ∀ v m, j.extra v.I m → VerifyBoolCode (ground j v m) lib)
    (price : ∀ n ≤ 29, j.fee + (j.H.charge 24 + j.H.charge n + j.H.charge 24) ≤ fee) :
    Runs ((j.pay fee).under 48) lib btcdRV64OpcodeEqualVerifyBase opcodeArgs 136 := by
  have follows : Follows j lib btcdRV64OpcodeEqualBase 136 (equal false) := by
    intro v s name e
    refine (equal_follows deep enough needs v s name e).mono fun t ⟨back, done⟩ => ⟨back, ?_⟩
    rw [← equal_stack v.data.bytes]
    exact done.after e.given
  exact (wrapped equalVerify_wraps code verify (by omega) price (fun _ _ => equal_shorter)
    follows).runs (kind := .equal true) (by decide) rfl fun _ _ st => equal_verify st

end BtcLean.Impl.ISA.RV64.Loop
