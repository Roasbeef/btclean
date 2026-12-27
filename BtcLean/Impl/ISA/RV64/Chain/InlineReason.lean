import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
  # Strings that a reject path of Core on RV64 builds itself

  For most rejections of a transaction the compiler has replaced the constructor of the
  strings by its code. The function requests the block for the reason, copies the text
  and stores the fields. The message is empty.

  Checked claims:
  * `Desk.inline`, `Desk.inlineAny`: afterwards both strings exist.
  * `Desk.short`: the same for a reason that fits into the object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {m1 m0 m mid heap : Memory}
  {sp st a b d : Word} {n c k : Nat} {R : List (Word × Nat)}

/-- Both strings exist and the state is still fresh. -/
structure Ready (p : Permissions) (H : Heap (Data p)) (R : List (Word × Nat)) (st a b : Word)
    (c n : Nat) (m1 heap : Memory) : Prop where
  /-- The strings. -/
  texts : ∃ x y : Text, x.at_ = a ∧ x.size = n ∧ y.at_ = b ∧ y.size = 0 ∧ y.blocks = [] ∧
    Texts p H R c [y, x] m1 heap
  /-- The state. -/
  fresh : FreshState p H st heap

/-- A step that leaves both strings in memory. -/
private theorem built (desk : Desk p H R sp st a b m1) (h : Texts p H R c [] m1 m)
    (fresh : FreshState p H st m) (step : Since H [] [(a, 32), (b, 32), below sp] k m heap)
    {bs : List (Word × Nat)} (reason : StringAt p H a n bs heap) (new : ∀ q ∈ bs, Unused H m q)
    (ptr : readLE heap b 8 = b + 16#64) (size : readLE heap (b + 8#64) 8 = 0#64) :
    Ready p H R st a b (c + k) n m1 heap := by
  have one := h.push (t := ⟨a, n, bs⟩) step (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨desk.oneIn, desk.twoIn, desk.stackIn⟩) (by simp) reason new desk.oneTaken (by simp)
  have two := one.push (t := ⟨b, 0, []⟩) (T := []) (d := 0) .refl (by simp) (by simp)
    ⟨size, b + 16#64, ptr, .inl ⟨rfl, Nat.zero_le _, rfl⟩⟩ (by simp) desk.twoTaken
    (by simpa using desk.slots.symm)
  exact ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, two⟩, fresh.since step (by
    simpa using ⟨desk.stateOne.symm, desk.stateTwo.symm, desk.stateGap⟩)⟩

/-- The new block and the places of the reject path. -/
theorem Desk.block {S T : List (Word × Nat)} (desk : Desk p H R sp st a b m1)
    (first : Since H [] S 0 m1 m) (grant : H.Grant T m mid n d) :
    Owned p.readable p.writable 16 (d, n) ∧ Apart (d, n) (a, 32) ∧ Apart (d, n) (b, 32) ∧
      Apart (d, n) (below sp) := by
  have new : Unused H m1 (d, n) := (unused_grant grant).since first
  exact ⟨granted_own grant, new.apart desk.oneTaken, new.apart desk.twoTaken,
    new.apart desk.stackTaken⟩

/-- The reason has a block. The request may change any part of the stack below the
function. -/
theorem Desk.inlineAny {T : List (Word × Nat)} (desk : Desk p H R sp st a b m1)
    (h : Texts p H R c [] m1 m0) (fresh : FreshState p H st m0)
    (early : Changes [(a, 32), (b, 32), below sp] m0 m) (grant : H.Grant T m mid (n + 1) d)
    (low : ∀ q ∈ T, Part q (below sp)) (small : n + 1 ≤ 57344)
    (stores : Changes [(a, 32), (b, 32), (d, n + 1), below sp] mid heap)
    (ptr : readLE heap a 8 = d) (size : readLE heap (a + 8#64) 8 = BitVec.ofNat 64 n)
    (room : readLE heap (a + 16#64) 8 = BitVec.ofNat 64 n)
    (ptr' : readLE heap b 8 = b + 16#64) (size' : readLE heap (b + 8#64) 8 = 0#64) :
    Ready p H R st a b (c + 1) n m1 heap := by
  have taken := h.step.owned desk.oneTaken
  have places : ∀ q ∈ [(a, 32), (b, 32), below sp], H.Owned m0 q.1 q.2 := by
    simpa using ⟨taken, h.step.owned desk.twoTaken, h.step.owned desk.stackTaken⟩
  have first : Since H [] [(a, 32), (b, 32), below sp] 0 m0 m := .changes early places
  have next : Since H [] [(a, 32), (b, 32), below sp] 1 m0 mid :=
    (first.trans (.grant grant) (by simp) fun q mem =>
      .inl ⟨_, by simp, low q mem⟩).less (by rw [units_one small])
  have new : Unused H m0 (d, n + 1) := (unused_grant grant).since first
  have mine := H.inside mid d (n + 1) grant.live
  have own : ∀ q ∈ [(a, 32), (b, 32), (d, n + 1), below sp], H.Owned mid q.1 q.2 := by
    simpa using ⟨next.owned taken, next.owned (h.step.owned desk.twoTaken), mine,
      next.owned (h.step.owned desk.stackTaken)⟩
  have last := next.trans (Since.changes stores own) (by simp) (by
    simpa [Part.refl] using .inr new)
  refine built desk h fresh last ⟨size, d, ptr, .inr ⟨n, rfl, le_refl _, ?_, room, grant.nonzero,
    ⟨⟨Nat.mod_one _, grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩,
      grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩, ?_, new.apart taken⟩⟩
    (by simpa using new) ptr' size'
  · unfold largeLimit
    omega
  · rw [(Heap.same stores own).2.1]
    exact grant.live

/-- The reason has a block. -/
theorem Desk.inline (desk : Desk p H R sp st a b m1) (h : Texts p H R c [] m1 m0)
    (fresh : FreshState p H st m0) (early : Changes [(a, 32)] m0 m)
    (grant : H.Grant [(sp - 4096#64, 4096)] m mid (n + 1) d) (small : n + 1 ≤ 57344)
    (stores : Changes [(a, 32), (b, 32), (d, n + 1), below sp] mid heap)
    (ptr : readLE heap a 8 = d) (size : readLE heap (a + 8#64) 8 = BitVec.ofNat 64 n)
    (room : readLE heap (a + 16#64) 8 = BitVec.ofNat 64 n)
    (ptr' : readLE heap b 8 = b + 16#64) (size' : readLE heap (b + 8#64) 8 = 0#64) :
    Ready p H R st a b (c + 1) n m1 heap :=
  desk.inlineAny h fresh (by region) grant (by
    simp only [List.mem_singleton, forall_eq]
    region) small stores ptr size room ptr' size'

/-- The reason has no block. -/
theorem Desk.short (desk : Desk p H R sp st a b m1) (h : Texts p H R c [] m1 m)
    (fresh : FreshState p H st m) (small : n ≤ 15)
    (stores : Changes [(a, 32), (b, 32), below sp] m heap)
    (ptr : readLE heap a 8 = a + 16#64) (size : readLE heap (a + 8#64) 8 = BitVec.ofNat 64 n)
    (ptr' : readLE heap b 8 = b + 16#64) (size' : readLE heap (b + 8#64) 8 = 0#64) :
    Ready p H R st a b c n m1 heap := by
  have step : Since H [] [(a, 32), (b, 32), below sp] 0 m heap :=
    .changes stores (by simpa using ⟨h.step.owned desk.oneTaken, h.step.owned desk.twoTaken,
      h.step.owned desk.stackTaken⟩)
  exact built desk h fresh step ⟨size, _, ptr, .inl ⟨rfl, small, rfl⟩⟩ (by simp) ptr' size'

end BtcLean.Impl.ISA.RV64.Chain
