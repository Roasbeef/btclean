import BtcLean.Impl.ISA.RV64.VerifyPairRelease

/-!
  # Returning from RV64 VerifyScript with a two-item main stack

  The linked loop advances after the first response. Only the second
  response reaches the outer release. No payload storage remains live
  at the call that frees the main stack array.

  Checked claims:
  * The calls release both payloads in order and then the array.
  * The return restores the caller and keeps the computed verdict,
    saved guard and all protected bytes across the three responses.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf cap fresh link ptr size array addr last limit : Word}
  {live keep : Word → Prop} {response : State → Option State} {s t u v : State}
  {n k : Nat}

/-- After releasing the first payload the destructor reads the
second header through the advanced iterator. -/
theorem TwoItems.next (h : TwoItems p live s.mem sp array ptr addr n k)
    (env : Cleanup p live base sp guard canary r t.mem)
    (pc : t.pc = base + 448) (leave : Leaving r sp guard verdict t.regs)
    (cursor : t.regs 8 = array) (stop : t.regs 9 = array + 48)
    (kept : Tokenizer.Keeps (pairRemaining live array addr k) s.mem t.mem) :
    CheckedArrives p t (SelectedPayload base sp guard verdict (array + 24) (array + 48)
      addr r t.mem) ∧ readLE t.mem (array + 24 + 16) 8 = addr + word k := by
  obtain ⟨loc, rs, out⟩ := t
  dsimp only at pc leave cursor stop env kept
  subst loc
  have second := h.second.after (out := out) (fun i hi =>
    kept.read ((h.regions.1.field 24 24 (by decide)).field i 8 hi))
  have align : array.toNat % 8 = 0 := by have := h.slots.2.2.1; omega
  obtain ⟨t, path, dest, same, held, cur, end', data⟩ :=
    destroyNext env.code.1 leave cursor stop (by simp)
      (Spend.rvSlot h.slots.1.2.1 align (by decide) (by decide) (by decide))
      second.1 env.code.2.1
  rw [ite_eq_right h.top.1.1] at dest
  exact ⟨⟨t, path, dest, same, held, cur, end', data⟩, second.2.2⟩

/-- At the start of cleanup the two-item stack leads to three
checked calls and a finite return with the original verdict and
all live caller bytes intact. -/
theorem finishTwo (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0)
    (h : TwoItems p live s.mem sp array ptr addr n k)
    (runtime : PairReleases p live response base sp array ptr addr n k s) :
    ∃ back, PairDeleted p live response base sp array ptr addr n k s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨_, freeFirst, freeSecond, freeArray⟩ := h.regions
  have align : array.toNat % 8 = 0 := by have := h.slots.2.2.1; omega
  have read := h.slots.1.2.1
  obtain ⟨mid, first, site, held, cur, stop, preserved⟩ :=
    releaseSelected env (h.start env pc state empty finish)
      (Spend.rvSlot read align (by decide) (by decide) (by decide))
      h.first.2.2 h.data.1.1 (runtime.1 freeFirst)
  have prior : Tokenizer.Keeps live s.mem mid.mem :=
    fun a h => preserved a (.inl (.inl h))
  have during := env.after prior
  obtain ⟨next, limit⟩ := h.next during site held cur stop preserved
  obtain ⟨second, arrayCall⟩ := runtime.2 _ first site
  have access : DataAccess p.readable (array + 24 + 16) 8 := by
    rw [BitVec.add_assoc]
    exact Spend.rvSlot read align (by decide) (by decide) (by decide)
  obtain ⟨after, last, dest, leave, pos, end', kept⟩ :=
    releaseSelected during next access limit h.top.1.1 (second freeSecond)
  have same : Tokenizer.Keeps live s.mem after.mem :=
    fun a h => (kept a (.inl h)).trans (prior a h)
  have fields := stackKept (lo := 0) same env.frame.2
  have start := (fields 56 (by decide) (by decide)).trans h.stack.1
  have cap := h.stack.2.2
  rw [BitVec.add_assoc] at cap
  have endAt := (fields 72 (by decide) (by decide)).trans cap
  have done : after.regs 9 = array + 24 + 24 := by rw [BitVec.add_assoc]; exact end'
  obtain ⟨back, release, before, out, trace, ret, step, link, restored, result, stable⟩ :=
    returnArray (env.after same) dest leave start endAt pos done h.slots.1.1
      (arrayCall _ last dest freeArray)
  exact ⟨back, ⟨mid, after, first, last, release⟩, before, out, trace, ret, step, link,
    restored, result, fun a h => (stable a h).trans (same a h)⟩

end BtcLean.Impl.ISA.RV64.Verify
