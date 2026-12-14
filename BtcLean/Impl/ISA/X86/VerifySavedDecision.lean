import BtcLean.Impl.ISA.X86.VerifySavedTemplates
import BtcLean.Impl.ISA.Spend.SavedEmpty

/-!
  # The linked x86-64 decision for a saved number and an empty script

  The numeric input and the verifier's P2SH stack copy each make
  two allocation requests. The empty locking script leaves the
  original item for the truth and template checks.

  Checked claims:
  * The linked verifier reaches its success or unexpected witness
    branch according to scriptCheck on the selected input.
  * The path through this decision uses four allocation responses.
    Publishing the status and destroying the vectors follow it.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both Success)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp low fs canary data stop : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- With SIGPUSHONLY and CLEANSTACK off, P2SH enabled and an empty
locking script, a positive numeric input reaches the linked status
branch selected by scriptCheck, including the unexpected witness case. -/
theorem decideSavedNumber {flags : Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (picked : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [op]) (pk : coin.output.scriptPubKey.code.val = [])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (off : r 1 &&& 32 = 0) (onFlag : r 1 &&& 1 = 1)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      data stop input.scriptSig.code.val)
    (locking : EmptyScript p m sp (r 9) (r 6)) (safe : DisjointRead sp 2632 (r 6) 32)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (guards : SavedGuards live bias low)
    (suffix : Suffix p live remaining m bias sp low fs r flags (tx.inputWitness i))
    (heap : UnlockHeap p live response bias sp low fs r f m)
    (copy : CopyHeap p live response bias sp low fs r f m) :
    ∃ s t u v w x y buf src dst ptr,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s ∧
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 324)
        n buf src t ∧
      ViaCopies p live response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u ∧
      Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u ∧
      CheckedTrace p u v ∧
      SavedCall live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m
        buf src dst ptr n v ∧
      CheckedTrace p v w ∧
      SavedBack live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m
        buf src dst ptr n w ∧
      CheckedTrace p w x ∧
      TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9) src (src + 24) w.mem true x ∧
      CheckedTrace p x y ∧
      Chosen (bias + coreAMD64VerifyScriptBase) sp fs (r 9) src (src + 24)
        (cleared w.mem sp flags.witness) (Script.scriptCheck flags coins i tx) y := by
  have slot := fun h => (suffix.status h).mono suffix.subset
  have body := suffix.image.mono suffix.subset
  obtain ⟨s, t, u, v, buf, src, dst, ptr, path, first, run, done, _, via, saved, setup, call⟩ :=
    reachSavedNumber sig pos bound opcode ctx warm stack off onFlag unlock suffix.frame slot
      num suffix.text body heap copy
  obtain ⟨w, x, locked, back, branch, choice⟩ :=
    runSavedEmpty ctx num suffix.text body guards pos bound suffix.frame slot locking suffix.script
      path run saved setup (via.storage done) call
  have env := suffix.savedTests ctx locking safe path run saved (setup.trans locked) back
  obtain ⟨_, y, tests, verdict⟩ :=
    chooseSavedNumber env (suffix.savedInputs back) choice
  rw [Spend.scriptCheck_savedEmpty flags ordered picked spent sig pk pos bound opcode]
  exact ⟨s, t, u, v, w, x, y, buf, src, dst, ptr, path, first, run, done, via, saved, setup,
    call, locked, back, branch, choice, tests, verdict⟩

end BtcLean.Impl.ISA.X86.Verify
