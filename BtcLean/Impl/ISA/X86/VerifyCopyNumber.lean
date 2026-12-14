import BtcLean.Impl.ISA.X86.VerifyCopyEntry
import BtcLean.Impl.ISA.X86.VerifyCopyReady

/-!
  # The numeric scriptSig at the first x86-64 interpreter call

  The linked interpreter allocates the serialized byte and a vector
  header. The verifier's locking script pointer and saved witness sit
  outside the first execution data record and the stack header.

  Checked claims:
  * An unlocking script containing OP_1 through OP_16 returns at
    offset 324 with its encoded byte in the first stack element.
  * With P2SH enabled that return satisfies the linked copy path's
    preconditions, preserving the inputs and live caller slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Both Success)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias base sp low fs canary data stop src buf : Word} {n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- The runtime answers the two numeric requests at the reached
unlocking interpreter entry. -/
def UnlockHeap (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp low fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ s, CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s →
    EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 324 (r 7) 2176 s →
    Allocations p live response (bias + coreAMD64EvalScriptBase) low s

/-- The first call returns with its saved arguments, status register,
caller saves, witness and main stack pointer. Protected reads retain
their original values. -/
def Unlocked (live : Word → Prop) (base sp low fs canary : Word)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.fsBase = fs ∧ t.regs 15 = r 9 ∧ Saved t.mem sp canary r ∧ Inputs t.mem sp r ∧
    readLE t.mem (sp + 1952#64) 8 = witness base (r 2) ∧
    readLE t.mem (sp + 1920#64) 8 = sp + 1984#64 ∧
    ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE m a k

/-- The positive result and the saved P2SH bit establish the one-byte
copy inputs. Reads outside the first call's footprint survive. -/
theorem copyNumber (call : UnlockingCall base sp fs canary r m s)
    (done : Success p live s.regs s.mem low sp fs (r 9) (base + 324) n buf src t)
    (status : Status p sp (r 9)) (depth : sp = low + 136) (frame : Span live sp 2640)
    (pos : 0 < n) (bound : n ≤ 16) (onFlag : r 1 &&& 1 = 1) :
    CopyStart base sp buf src t ∧ Unlocked live base sp low fs canary r m t := by
  obtain ⟨args, same, saved, inputs, vectors, ptr⟩ := call
  obtain ⟨pc, tls, ⟨top, _, bp, _, _, _, err⟩, yes, _, _, header, item, effects⟩ := done
  have fixed := callFixed args (.inl rfl) effects status depth frame
  have keep : ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE m a k :=
    fun a k safe => (callRead args (.inl rfl) effects safe).trans (same a k safe.2.2)
  obtain ⟨_, _, stack, rbp, error, dst, _⟩ := args
  have len : (Script.ScriptNum.encode n).length = 1 := by
    interval_cases n <;> decide +kernel
  have vec := item.1
  rw [len] at vec
  rw [stack, BitVec.add_assoc] at top
  rw [dst] at header
  have fields : Inputs t.mem sp r := by
    simp (disch := decide) only [Inputs, fixed]
    exact inputs
  refine ⟨⟨pc, top, bp.trans rbp, yes, ?_, header, vec⟩,
    tls, err.trans error, ?_, fields, ?_, ?_, keep⟩
  · rw [fields.2.2.2.1]
    have bit := congrArg (BitVec.truncate 32) onFlag
    unfold BitVec.truncate at bit
    rw [BitVec.setWidth_and] at bit
    exact bit
  · simp (disch := decide) only [Saved, fixed]
    exact saved
  · rw [fixed _ _ (by decide) (by decide) (by decide) (by decide)]
    exact ptr
  · rw [fixed _ _ (by decide) (by decide) (by decide) (by decide)]
    exact vectors.1

/-- VerifyScript reaches the P2SH branch with the exact single encoded
stack element returned by the linked unlocking interpreter. -/
theorem unlock_numeric {input : TxIn} (sig : input.scriptSig.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (off : r 1 &&& 32 = 0) (onFlag : r 1 &&& 1 = 1)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      data stop input.scriptSig.code.val)
    (frame : Span live sp 2640) (slot : r 9 ≠ 0 → Span live (r 9) 4)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (heap : UnlockHeap p live response bias sp low fs r f m) :
    ∃ s t buf src,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s ∧
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 324)
        n buf src t ∧
      CopyStart (bias + coreAMD64VerifyScriptBase) sp buf src t ∧
      Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m t := by
  obtain ⟨_, s, path, call⟩ := reachUnlocking (f := f) ctx warm stack off
  rw [sig] at unlock
  have prog := unlock.forCall ctx path call.2.1 call.1 (.inl rfl)
    (ctx.exec.2 324 (by decide +kernel)).1
  have helpers := num.forCall ctx frame slot path call.2.1 call.1 (.inl rfl) call.2.2.2.2.1
  have pc := call.1.1
  rw [eval_location] at pc
  have entry : (⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
    rw [← pc, ← call.1.2.1]
  have alloc := heap s path call.1
  rw [← entry] at alloc
  have run := Eval.Numeric.returns_positive prog pos bound opcode helpers alloc
  rw [entry] at run
  obtain ⟨before, t, buf, src, via, _, step, success⟩ := run
  exact ⟨s, t, buf, src, path, call, via.append (.tail .refl step), success,
    copyNumber call success ctx.status num.depth frame pos bound onFlag⟩

end BtcLean.Impl.ISA.X86.Verify
