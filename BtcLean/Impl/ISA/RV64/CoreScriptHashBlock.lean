import BtcLean.Impl.ISA.RV64.CoreScriptHashSnapshot

/-!
  # The block of the redeem script on RV64

  A redeem script of more than 28 bytes has a block of its own, from malloc.
  It goes back with free after the script has run.

  Checked claims:
  * Both calls keep the two stacks and the local variables.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {back data out out' : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k n cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {g : Nat → Word} {u : State} {post : State → Prop}
  {b : Word × Nat}

/-- The scratch space is in the range of the function. -/
private theorem scratch (R : VerifyCall) : ∃ r ∈ R.ranges, Part (callRange R.sp) r :=
  ⟨R.range, by simp [VerifyCall.ranges], R.slot 18446744073709547520#64 4096 (by decide)⟩

/-- Its slots avoid the variables. -/
private theorem above_gap (above : Above vals) :
    ∀ o ∈ scratchSlots, ∀ z ∈ cellSlots vals, SlotsApart o z := by
  intro o mem z mem'
  obtain rfl := List.mem_singleton.mp mem
  exact (above z mem').1

/-- The place of the temporary block in the list does not matter. -/
private theorem temp_first : (verifyBlocks out cap rows out' cap' rows' (b :: temp)).Perm
    (b :: verifyBlocks out cap rows out' cap' rows' temp) := by
  unfold verifyBlocks
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_middle

/-- malloc adds a temporary block. -/
theorem VerifyStage.request
    (h : VerifyStage H S base start R mine (k + 1) u.mem vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.malloc).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite R.sp g back v → v.regs 10 ≠ 0 →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows'
        ((v.regs 10, n) :: temp) → Served p lib post v) : Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine CoreSpend.request fixed.ses fixed.frame (by decide) call even h.work trail
    (scratch R) count pos limit fun v site grant work trail' => ?_
  have keep : H.Keeps ([] ++ spots R.sp scratchSlots) u.mem v.mem := grant.keeps
  have state : VerifyState H S base start R mine k v.mem vals
      ((v.regs 10, n) :: verifyBlocks out cap rows out' cap' rows' temp) :=
    ⟨h.state.kept (rs := []) (os := scratchSlots) fixed keep (by simp) (above_gap above)
      (fun o mem => (above o mem).2), work, _, trail',
      List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun b mem =>
        List.mem_cons_of_mem _ (listed b mem)⟩⟩
  exact next v site grant.nonzero (h.resume (rs := []) (os := scratchSlots) fixed keep (by simp)
    (by decide) (by decide) (state.perm temp_first.symm))

/-- free removes it again. -/
theorem VerifyStage.giveBack
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows'
      ((data, n) :: temp))
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.free).base back u)
    (even : back.toNat % 2 = 0) (block : u.regs 10 = data)
    (next : ∀ v, CallSite R.sp g back v →
      H.Keeps ([(data, n)] ++ spots R.sp scratchSlots) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have state := h.state.perm temp_first
  obtain ⟨names, trail, listed⟩ := state.trail
  refine CoreSpend.giveBack fixed.ses fixed.frame (by decide) call even state.work
    trail (scratch R) ⟨(data, n), List.mem_append_right _ (listed _ List.mem_cons_self), .refl⟩
    block fun v site gone work trail' => ?_
  have keep : H.Keeps ([(data, n)] ++ spots R.sp scratchSlots) u.mem v.mem := gone.keeps
  exact next v site keep (h.resume (rs := [(data, n)]) (os := scratchSlots) fixed keep
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩) (by decide) (by decide)
    ⟨state.kept (rs := [(data, n)]) (os := scratchSlots) fixed keep
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩) (above_gap above)
      (fun o mem => (above o mem).2), work, _, trail', fun b mem =>
        listed b (List.mem_cons_of_mem _ mem)⟩)

/-- operator delete does the same for a block of a stack element. -/
theorem VerifyStage.destroy
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows'
      ((data, n) :: temp))
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.delete).base back u)
    (even : back.toNat % 2 = 0) (block : u.regs 10 = data) (count : u.regs 11 = word n)
    (short : n < 2 ^ 64)
    (next : ∀ v, CallSite R.sp g back v →
      H.Keeps ([(data, n)] ++ spots R.sp scratchSlots) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u :=
  (h.state.perm temp_first).destroy fixed above call even block count short
    fun v site keep state => next v site keep (h.resume (rs := [(data, n)]) (os := scratchSlots)
      fixed keep (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩) (by decide)
      (by decide) state)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
