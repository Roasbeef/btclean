import BtcLean.Impl.ISA.X86.VerifySavedStack

/-!
  # The x86-64 locking interpreter entry after a numeric scriptSig

  The two numeric allocations and the two saved stack allocations
  are the only external calls on this path.

  Checked claims:
  * With P2SH enabled and SIGPUSHONLY off, a single OP_1 through
    OP_16 reaches the locking interpreter with the main and saved
    stacks both holding the encoded input number.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both Success)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp low fs canary data stop : Word} {n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State}

/-- The linked verifier evaluates the numeric input, saves a copy
and passes the main stack and original locking script pointer to the
second interpreter. Both stacks hold the exact serialized input number. -/
theorem reachSavedNumber {input : TxIn} (sig : input.scriptSig.code.val = [op])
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
    ∃ s t u v buf src dst ptr,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s ∧
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 324)
        n buf src t ∧
      Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m t ∧
      ViaCopies p live response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u ∧
      Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u ∧
      CheckedTrace p u v ∧
      SavedCall live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m
        buf src dst ptr n v := by
  obtain ⟨s, t, u, buf, src, dst, ptr, path, call, run, done, fields, via, saved⟩ :=
    saveNumber sig pos bound opcode ctx warm stack off onFlag unlock frame slot num text body
      heap copy
  obtain ⟨_, v, setup, passed⟩ :=
    passSavedNumber ctx pos bound frame body path run done fields via saved
  exact ⟨s, t, u, v, buf, src, dst, ptr, path, call, run, done, fields, via, saved, setup, passed⟩

end BtcLean.Impl.ISA.X86.Verify
