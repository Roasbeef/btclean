import BtcLean.Impl.ISA.X86.VerifyTruth
import BtcLean.Impl.ISA.X86.EvalPositiveReturn

/-!
  # Positive stack values at the second x86-64 interpreter return

  The verifier must branch on actual bytes in the fresh vector. Both
  the item contents and the read permissions follow from the checked
  execution and the two successful allocations.

  Checked claims:
  * The stack header and the one-byte payload give a readable range.
  * Every positive small-number result selects the true continuation.
    The scan preserves the memory it receives at interpreter return.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {bias base sp fs err canary low buf fresh data stop : Word} {n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t : State} {f : Flags}

private theorem oneByte (pos : 0 < n) (bound : n ≤ 16) :
    (Script.ScriptNum.encode n).length = 1 ∧
    Script.castToBool (Script.ScriptNum.encode n) = true := by
  interval_cases n <;> decide +kernel

/-- The two fresh allocations support the verifier's loads of the last
vector and the serialized payload. The linked scan selects the true
branch for every positive small number. -/
theorem positiveItem (mapped : Mapped base truthCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624) (status : r 15 = err) (ok : r 0 = 1)
    (pos : 0 < n) (bound : n ≤ 16)
    (byte : Number.Allocation live p buf)
    (element : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header m (sp + 1984#64) fresh (fresh + 24) (fresh + 24))
    (holds : Output.Holds m fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p ⟨base + 523, r, f, m, fs⟩
      (TopChoice base sp fs err fresh (fresh + 24) m true) := by
  obtain ⟨len, truth⟩ := oneByte pos bound
  obtain ⟨⟨start, finish, _⟩, contents⟩ := holds
  rw [len] at finish
  have view : ScriptRange m buf (buf + 1) (Script.ScriptNum.encode n) := by
    refine ⟨?_, by rw [len]; decide, contents⟩
    have fit := byte.2.2.2.1
    rw [len, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt fit
  have read : UserSpan p.readable buf (Script.ScriptNum.encode n).length :=
    len.symm ▸ byte.1.2.1
  rw [← truth]
  exact singleItem mapped access write top bp status ok header element.1.2.1
    start finish view read ex

/-- The second interpreter restores the verifier's stack pointer, frame
pointer and status register before the verifier tests the returned item. -/
theorem testPositive (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : Success p live s.regs s.mem low sp fs (r 9) (base + 523) n buf fresh t)
    (pos : 0 < n) (bound : n ≤ 16)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped base truthCode t.mem) (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p t (TopChoice base sp fs (r 9) fresh (fresh + 24) t.mem true) := by
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨_, _, top, bp, status, dst, _⟩ := call
  obtain ⟨ret, thread, ⟨rsp, _, rbp, _, _, _, errReg⟩, ok, byte, vector, header, item, _⟩ := done
  dsimp only at ret thread rsp rbp errReg ok header item mapped ⊢
  subst pc seg
  rw [dst] at header
  rw [top, BitVec.add_assoc] at rsp
  exact positiveItem mapped access write rsp (rbp.trans bp) (errReg.trans status) ok
    pos bound byte vector header item ex

/-- From the second linked interpreter entry, every positive small
constant returns through the call link and passes the verifier's Boolean
test. The two allocations are the only runtime requests. -/
theorem runPositive
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s)
    (prog : Eval.Program p s.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) s.regs data stop [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live s.mem s.regs (bias + coreAMD64EvalScriptBase) sp low fs (r 9) canary n)
    (runtime : Allocations p live response (bias + coreAMD64EvalScriptBase) low s)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped (bias + coreAMD64VerifyScriptBase) truthCode s.mem)
    (ex : UserSpan p.executable (bias + coreAMD64VerifyScriptBase) truthCode.size)
    (reserve : Span live (bias + coreAMD64VerifyScriptBase) truthCode.size) :
    ∃ t u buf fresh,
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf fresh s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
        n buf fresh t ∧
      CheckedTrace p t u ∧ TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9)
        fresh (fresh + 24) t.mem true u := by
  have pc := call.1
  rw [eval_location] at pc
  have entry : (⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
    rw [← pc, ← call.2.1]
  have alloc : Allocations p live response (bias + coreAMD64EvalScriptBase) low
      ⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ := by
    rw [entry]
    exact runtime
  have done := returns_positive prog pos bound opcode env alloc
  rw [entry] at done
  obtain ⟨before, t, byte, item, run, _, step, success⟩ := done
  have path := run.append (.tail .refl step)
  obtain ⟨_, u, scan, choice⟩ :=
    testPositive call success pos bound access write (path.mapped mapped ex reserve) ex
  exact ⟨t, u, byte, item, path, success, scan, choice⟩

end BtcLean.Impl.ISA.X86.Verify
