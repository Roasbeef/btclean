import BtcLean.Impl.ISA.X86.VerifySavedReturn
import BtcLean.Impl.ISA.X86.VerifyPositiveSpend

/-!
  # The x86-64 return on a numeric input and empty locking script

  With P2SH enabled, the verifier saves a separate copy of the
  original stack. The locking script preserves the input number.
  Both templates miss and a nonempty witness is unexpected when
  witness validation applies.

  Checked claims:
  * The verifier's returned Boolean agrees with scriptCheck on the
    selected input for OP_1 through OP_16.
  * The four actual allocations and their four matching sized deletes
    are the only external responses on the checked trace.
  * The original caller, stack pointer and nonvolatile registers
    are restored. The optional status receives zero or 42.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp low fs canary data stop ret : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- The four release responses apply only after the two numeric
allocations, two copy allocations and a checked path to the decision. -/
def SavedDeletes (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias sp low fs : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ s t u y buf src dst ptr,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s →
    Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t →
    ViaCopies p live response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u →
    SavedStorage p live buf src dst ptr → CheckedTrace p u y →
    FourReleases p remaining response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr y

/-- With P2SH enabled, SIGPUSHONLY and CLEANSTACK off, a single
positive input opcode and an empty locking script, VerifyScript
returns the selected scriptCheck verdict after releasing both
stacks. An unexpected witness yields false and status 42. -/
theorem returns_savedEmpty {flags : Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (picked : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [op]) (pk : coin.output.scriptPubKey.code.val = [])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret)
    (off : r 1 &&& 32 = 0) (onFlag : r 1 &&& 1 = 1)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      data stop input.scriptSig.code.val)
    (locking : EmptyScript p m sp (r 9) (r 6)) (safe : DisjointRead sp 2632 (r 6) 32)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (guards : SavedGuards live bias low)
    (suffix : Suffix p live remaining m bias sp low fs r flags (tx.inputWitness i))
    (heap : UnlockHeap p live response bias sp low fs r f m)
    (copy : CopyHeap p live response bias sp low fs r f m)
    (deletes : SavedDeletes p live remaining response bias sp low fs r f m) :
    let ok := Script.scriptCheck flags coins i tx
    ∃ s t u y buf src dst ptr,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t ∧
      ViaCopies p live response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u ∧
      SavedStorage p live buf src dst ptr ∧ CheckedTrace p u y ∧
      ThroughSaved p remaining response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr y
        (Returned r remaining m sp low fs ret ok (finalCode ok)) := by
  obtain ⟨s, t, u, v, w, x, y, buf, src, dst, ptr, path, _, run, done, via, saved, setup,
      _, locked, back, branch, _, tests, chosen⟩ :=
    decideSavedNumber ordered picked spent sig pk pos bound opcode ctx warm stack off onFlag
      unlock locking safe num guards suffix heap copy
  have trace := setup.trans locked
  have route := branch.trans tests
  have all := trace.trans route
  have alloc := via.storage done
  have clean := suffix.savedCleanup ctx stack link num.depth path run saved trace back
  have text := (suffix.savedTests ctx locking safe path run saved trace back).text
  obtain ⟨_, _, _, _, _, _, _, _, _, _, both, keep⟩ := back
  obtain ⟨read, start, mid, after, main, last, endCall, publish, site, first, second,
      jump, entry, third, fourth, before, out, tail, stop, step, pc, seg, restore, answer,
      status, same⟩ :=
    returnSavedNumber text clean ctx.status suffix.status suffix.frame suffix.subset alloc both
      route chosen (deletes s t u y buf src dst ptr path run via alloc all)
  refine ⟨s, t, u, y, buf, src, dst, ptr, path, run, via, alloc, all, read, start, mid, after,
    main, last, endCall, publish, site, first, second, jump, entry, third, fourth, before, out,
    tail, stop, step, pc, seg, restore, answer, status, ?_⟩
  intro a k protectedRead
  exact (same a k protectedRead.1 protectedRead.2.2).trans
    (keep a k ⟨protectedRead.1.mono suffix.subset, protectedRead.2⟩)

end BtcLean.Impl.ISA.X86.Verify
