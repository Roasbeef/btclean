import BtcLean.Impl.ISA.X86.VerifyCopyNumber

/-!
  # Saving the actual numeric scriptSig result on x86-64

  The first interpreter returns the source byte and its enclosing
  element. The two verifier allocations use the same operator new
  bytes as the insertion helper at the common image bias.

  Checked claims:
  * A numeric scriptSig with P2SH enabled follows four allocation
    requests through the common locking script setup at offset 408.
  * The verifier has both the source and a separate saved copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both Success owned)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp low fs canary data stop : Word} {n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State}

/-- The copy allocator answers the requests following the two
actual allocations of the unlocking interpreter. -/
def CopyHeap (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp low fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ s t buf src,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s →
    Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t →
    Number.Allocation live p buf → StackMove.Allocation (owned live buf) p src →
    CopyRuntime p live response (bias + coreAMD64VerifyScriptBase) sp buf src t

/-- From verifier entry with a positive numeric input, the first
interpreter pushes the number and the verifier saves the byte in
a separate allocation before preparing the locking script call. -/
theorem saveNumber {input : TxIn} (sig : input.scriptSig.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (off : r 1 &&& 32 = 0) (onFlag : r 1 &&& 1 = 1)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      data stop input.scriptSig.code.val)
    (frame : Span live sp 2640) (slot : r 9 ≠ 0 → Span live (r 9) 4)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode)
    (body : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size)
    (heap : UnlockHeap p live response bias sp low fs r f m)
    (copy : CopyHeap p live response bias sp low fs r f m) :
    ∃ s t u buf src dst ptr,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s ∧
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 324)
        n buf src t ∧
      Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m t ∧
      ViaCopies p live response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u ∧
      Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u := by
  obtain ⟨s, t, buf, src, path, call, run, done, start, fields⟩ :=
    unlock_numeric sig pos bound opcode ctx warm stack off onFlag unlock frame slot num heap
  have ⟨_, _, _, _, byte, item, _⟩ := done
  obtain ⟨alloc, entry, reserve⟩ := num.allocator
  have env : CopyResources p live (bias + coreAMD64VerifyScriptBase) sp buf src := by
    refine ⟨ctx.read, ctx.write, ?_, ?_, text.2.1, body, entry, reserve, byte, item⟩
    · have aligned := ctx.aligned
      rw [BitVec.toNat_add]
      change (sp.toNat + 1864) % 2 ^ 64 % 16 = 8
      omega
    · simpa using frame.field 0 2632 (by decide)
  have mapped := run.mapped (Eval.preserve path text.1 text.2.1) text.2.1 body
  have operator := run.mapped (Eval.preserve path alloc entry) entry reserve
  obtain ⟨dst, ptr, u, via, saved⟩ := saveByte env mapped operator start
    (copy s t buf src path run byte item)
  exact ⟨s, t, u, buf, src, dst, ptr, path, call, run, done, fields, via, saved⟩

end BtcLean.Impl.ISA.X86.Verify
