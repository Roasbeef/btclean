import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveSaved

/-!
  # What calls of `ActivateBestChain` of Core leave alone

  The calls of the function all start with the same stack pointer. A range in use that is apart
  from the stack of the callees and from the node keeps its bytes.

  Checked claims:
  * `DriveStayed.trans`: the facts compose, also when a call gives the node new ranges.
  * `DriveReady.after`: the stack of the callees is still there after calls.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {M : DriveModel σ}
  {sp f : Word} {r q : Nat → Word} {m mid heap : Memory} {S T U gone extra : List (Word × Nat)}
  {s : σ} {post : σ → (Nat → Word) → Memory → Prop} {goal : State → Prop}

/-- The calls have changed only the stack below `sp` and the ranges `S` of the node. -/
structure DriveStayed (p : Permissions) (H : Heap (Data p)) (S : List (Word × Nat)) (sp : Word)
    (m heap : Memory) : Prop where
  /-- Only writable bytes have changed. -/
  frozen : Frozen p m heap
  /-- Other bytes in use have their old values. -/
  copy : ∀ a n, H.Owned m a n → Outer ((sp - 2097152#64, 2097152) :: S) (a, n) → Copy m heap a a n
  /-- Ranges in use outside the node stay in use. -/
  owned : ∀ a n, H.Owned m a n → Outer S (a, n) → H.Owned heap a n

/-- Nothing has happened. -/
theorem DriveStayed.refl : DriveStayed p H S sp m m :=
  ⟨.refl, fun _ _ _ _ _ _ => rfl, fun _ _ own _ => own⟩

/-- Two calls in a row. -/
theorem DriveStayed.trans (h : DriveStayed p H S sp m mid) (g : Grows H S T m)
    (k : DriveStayed p H T sp mid heap) : DriveStayed p H S sp m heap := by
  refine ⟨h.frozen.trans k.frozen, fun a n own gap i lt => ?_,
    fun a n own gap => k.owned a n (h.owned a n own gap) (g (a, n) own gap)⟩
  have inner : Outer S (a, n) := fun q mem => gap q (.tail _ mem)
  have later := g (a, n) own inner
  exact (k.copy a n (h.owned a n own inner)
    (List.forall_mem_cons.mpr ⟨gap _ (.head _), later⟩) i lt).trans (h.copy a n own gap i lt)

/-- The new ranges of two calls in a row. -/
theorem DriveStayed.grows (h : DriveStayed p H S sp m mid) (g : Grows H S T m)
    (k : Grows H T U mid) : Grows H S U m :=
  fun q own gap => k q (h.owned _ _ own gap) (g q own gap)

/-- Ranges stay the same. -/
theorem Grows.refl : Grows H S S m := fun _ _ gap => gap

/-- A call of a function, as a fact about what stays. -/
theorem drive_stayed (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (h : DriveDoes p lib H M s f r m [] extra post) (link : (r 1).toNat % 2 = 0)
    (top : r 2 = sp) (k : ∀ q heap t, q 2 = sp → Keeps saved q r → Grows H (M.parts s) (M.parts t)
      m →
      (∀ a n, H.Owned m a n →
        Outer ((sp - 2097152#64, 2097152) :: (extra ++ M.parts s)) (a, n) → Copy m heap a a n) →
      (∀ a n, H.Owned m a n → Outer (M.parts s) (a, n) → H.Owned heap a n) →
      Frozen p m heap → post t q heap → Leads p lib ⟨r 1, q, heap⟩ goal) :
    Leads p lib ⟨f, r, m⟩ goal := by
  subst top
  exact drive_call keep h link fun q heap t top saves frozen grows copy owned out =>
    k q heap t top saves grows copy owned frozen out

/-- A call with no further ranges. -/
theorem drive_quiet (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (h : DriveDoes p lib H M s f r m [] [] post) (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (k : ∀ q heap t, q 2 = sp → Keeps saved q r → Grows H (M.parts s) (M.parts t) m →
      DriveStayed p H (M.parts s) sp m heap → post t q heap → Leads p lib ⟨r 1, q, heap⟩ goal) :
    Leads p lib ⟨f, r, m⟩ goal :=
  drive_stayed keep h link top fun q heap t top saves grows copy owned frozen out =>
    k q heap t top saves grows ⟨frozen, copy, owned⟩ out

/-- A later call from the same frame finds the same stack. -/
theorem DriveReady.next (h : DriveReady p H M s r m) (top : q 2 = r 2) :
    DriveReady p H M s q m :=
  ⟨top ▸ h.stack, top ▸ h.used, top ▸ h.clear⟩

/-- The stack is still there after calls. -/
theorem DriveReady.after {t : σ} (h : DriveReady p H M s r m)
    (stayed : DriveStayed p H (M.parts s) sp m heap)
    (grows : Grows H (M.parts s) (M.parts t) m) (top : q 2 = r 2) : DriveReady p H M t q heap :=
  ⟨top ▸ h.stack, top ▸ stayed.owned _ _ h.used h.clear, top ▸ grows _ h.used h.clear⟩

end BtcLean.Impl.ISA.RV64.Chain
