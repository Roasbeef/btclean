import BtcLean.Impl.ISA.RV64.VerifyCountFinish
import BtcLean.Impl.ISA.RV64.VerifyNopUnlock
import BtcLean.Impl.ISA.Spend.Nops

/-!
  # Empty locking script after a nonempty OP_NOP scriptSig

  Checked claims:
  * Both base evaluations succeed but the verifier rejects the
    empty final stack and agrees with scriptCheck.
  * The caller receives status 2 when requested, the saved
    registers and all reads outside the three frames and status.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary data stop : Word} {count : Nat}
  {response : State → Option State}

/-- With 1 through 201 OP_NOPs in scriptSig and an empty
scriptPubKey, the pinned verifier rejects the selected input
through its original return link for every witness. -/
theorem returns_nopsEmpty {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = List.replicate (count + 1) 97)
    (pk : coin.output.scriptPubKey.code.val = [])
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop (List.replicate (count + 1) 97))
    (limit : count < 201) (readable : Span p.readable data (count + 1))
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (slot : DisjointRead (child sp + -112) 112 (bias + coreRV64MemsetSlot) 8)
    (statics : StaticSafe (bias + coreRV64EvalScriptBase) sp)
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15))
    (locking : EmptyScript p m sp (r 15) (r 11))
    (lower : DisjointRead (child sp + -112) 112 (r 11) 32) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (fun t => LockingRejected 2 sp r m t ∧
        (t.regs 10 != 0) = BtcLean.Script.scriptCheck flags coins i tx) := by
  obtain ⟨s, path, call, _, _, headers, saved, ctx, warmed, keep⟩ :=
    reachPkNops loaded frames env runtime ready stack off unlock limit readable
      apart slot statics constants
  have empty : EmptyScript p s.mem sp (r 15) (r 11) := by
    refine ⟨⟨locking.1.1, locking.1.2.1, ?_⟩, locking.2⟩
    have same : readLE s.mem (r 11 + 28) 4 = readLE m (r 11 + 28) 4 :=
      keep _ _ (locking.2.field 28 4 (by decide)) (lower.field 28 4 (by decide))
    rw [same]
    exact locking.1.2.2
  obtain ⟨t, second, _, back⟩ :=
    evaluate ctx warmed call empty headers saved (by decide) (by decide)
  have after := ctx.after back.2.2.2.2.1
  obtain ⟨before, u, rest, ret, step, pc, regs, no, status, frame⟩ :=
    finish after.text ctx.read ctx.words stack link back (fun h => (warmed.status h).1)
      (fun h => (warmed.status h).2.1) warmed.value ctx.exec
  refine ⟨s, path, before, u, second.trans rest, ret, step,
    ⟨pc, regs, no, status, fun a n safe low => (frame _ _ safe).trans (keep a n safe low)⟩, ?_⟩
  rw [no, Spend.scriptCheck_nopsEmpty flags ordered selected spent sig pk limit]
  rfl

end BtcLean.Impl.ISA.RV64.Verify
