import BtcLean.Impl.ISA.RV64.VerifyTruth
import BtcLean.Impl.ISA.RV64.EvalPositiveReturn

/-!
  # Positive stack values at the second RV64 interpreter return

  The verifier must branch on actual bytes in the fresh vector. Both
  the item contents and the read permissions follow from the checked
  execution and the two successful allocations.

  Checked claims:
  * The stack header and the one-byte payload give a readable range.
  * Every positive small-number result selects the true continuation
    and preserves the verifier's arguments.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {bias base sp guard canary low buf fresh data stop : Word} {n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t : State}

private theorem oneByte (pos : 0 < n) (bound : n ≤ 16) :
    (Script.ScriptNum.encode n).length = 1 ∧
    Script.castToBool (Script.ScriptNum.encode n) = true := by
  interval_cases n <;> decide +kernel

/-- The two fresh allocations support the verifier's loads of the last
vector and the serialized payload. The linked scan selects the true
branch for every positive small number. -/
theorem positiveItem (mapped : Text.Mapped base truthCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Live r sp guard regs) (ok : regs 10 = 1)
    (pos : 0 < n) (bound : n ≤ 16)
    (byte : Number.Allocation live p buf)
    (element : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header m (sp + 56) fresh (fresh + 24) (fresh + 24))
    (holds : Output.Holds m fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩ (TopChoice base sp guard r regs m true) := by
  obtain ⟨len, truth⟩ := oneByte pos bound
  obtain ⟨⟨start, finish, _⟩, contents⟩ := holds
  rw [len] at finish
  have view : ScriptRange m buf (buf + 1) (Script.ScriptNum.encode n) := by
    refine ⟨?_, by rw [len]; decide, contents⟩
    have fit := byte.2.2.2.1
    rw [len, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt fit
  have read : Span p.readable buf (Script.ScriptNum.encode n).length := len.symm ▸ byte.1.2.1
  have words := element.2.2.1
  rw [← truth]
  exact singleItem mapped access aligned args ok header element.1.2.1 (by omega)
    start finish view read ex

/-- A positive second interpreter result supplies the actual stack
item and restores the verifier registers needed after the truth test. -/
theorem testPositive (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (pos : 0 < n) (bound : n ≤ 16)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (mapped : Text.Mapped base truthCode t.mem) (ex : TextAccess p base truthCode.size) :
    CheckedArrives p t (TopChoice base sp guard r s.regs t.mem true) := by
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨_, link, dst, _, _, _, _, _, _, _, args⟩ := call
  obtain ⟨ret, restored, ok, byte, element, header, holds, _⟩ := done
  dsimp only at ret restored ok header holds
  rw [link] at ret
  subst pc
  rw [dst] at header
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  have kept : Live r sp guard regs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  obtain ⟨u, path, site, same, intact, yes, witness, stack⟩ :=
    positiveItem mapped access aligned kept ok pos bound byte element header holds ex
  exact ⟨u, path, site, same, intact, yes, witness.trans s2, stack.trans s10⟩

/-- From the verifier's second call, a single OP_1 through OP_16
runs to the true stack-test continuation. The two reached allocation
requests supply all external transitions in this segment. -/
theorem runPositive
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (prog : Eval.Program p s.mem (bias + coreRV64EvalScriptBase) (child sp) guard canary
      s.regs data stop [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live s.mem s.regs (bias + coreRV64EvalScriptBase) (child sp) low
      guard canary n)
    (runtime : Allocations p live response (bias + coreRV64EvalScriptBase) low s)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (mapped : Text.Mapped (bias + coreRV64VerifyScriptBase) truthCode s.mem)
    (ex : TextAccess p (bias + coreRV64VerifyScriptBase) truthCode.size)
    (reserve : Span live (bias + coreRV64VerifyScriptBase) truthCode.size) :
    ∃ t u buf fresh,
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      CheckedTrace p t u ∧ TopChoice (bias + coreRV64VerifyScriptBase) sp guard r s.regs
        t.mem true u := by
  have pc := call.1
  rw [eval_location] at pc
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by
    rw [← pc]
  have alloc : Allocations p live response (bias + coreRV64EvalScriptBase) low
      ⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ := by rw [entry]; exact runtime
  have done := returns_positive prog pos bound opcode env alloc
  rw [entry] at done
  obtain ⟨before, t, byte, item, run, _, step, success⟩ := done
  have path := run.append (.single step)
  obtain ⟨u, scan, choice⟩ :=
    testPositive call success pos bound access aligned (path.mapped mapped ex reserve) ex
  exact ⟨t, u, byte, item, path, success, scan, choice⟩

end BtcLean.Impl.ISA.RV64.Verify
