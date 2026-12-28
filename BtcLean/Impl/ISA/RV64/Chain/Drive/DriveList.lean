import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveRun
import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
  # Core's `ActivateBestChain` on RV64 makes a list for the connected blocks

  Each round of the inner loop starts with a new list. The list has one empty record of 24 bytes
  in a new block of the heap.

  Checked claims:
  * `leads_newList`: the list is in place, and everything else that was in use is the same, apart
    from the stack below the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {P : DrivePlace}
  {M : DriveModel σ} {cell verdict : Word} {s t : σ} {r q : Nat → Word} {m heap : Memory}
  {goal : State → Prop}

set_option maxRecDepth 65536 in
/-- The program asks for a block of 24 bytes, clears it and stores its bounds in the frame. S4
points to the block and S3 to its end. -/
theorem leads_newList (calls : DriveCalls p lib H P M verdict)
    (heaps : lib.Covers (heapLibrary H)) (run : DriveRun p lib H P M verdict cell r m s q heap t)
    (held : M.holds t [] heap)
    (next : ∀ o out b, DriveRun p lib H P M verdict cell r m s o out t →
      Keeps [3, 4, 8, 9, 18, 21, 22, 23, 24, 25, 26, 27] o q →
      o 19 = b + 24#64 → o 20 = b → TraceAt p H (r 2 - 752#64) b 1 [] out → M.holds t [] out →
      Unused H heap (b, 24) →
      (∀ a n, H.Owned heap a n → Apart (r 2 - 2098160#64, 2097152) (a, n) →
        Apart (r 2 - 752#64, 24) (a, n) → Copy heap out a a n) →
      Leads p lib ⟨coreRV64ActivateBestBase + 388#64, o, out⟩ goal) :
    Leads p lib ⟨coreRV64ActivateBestBase + 350#64, q, heap⟩ goal := by
  have before : PLift (DriveRun p lib H P M verdict cell r m s q heap t ∧ M.holds t [] heap) :=
    ⟨run, held⟩
  have code' := run.act .activateBest
  have top := run.top
  have stack := run.stack
  have list := run.list
  rv_run code'
  refine leads_pause (known := fun e => Changes [(r 2 - 744#64, 16)] heap e) (by region) ?_
  intro m1 st1
  have used := before.down.1.used
  have first : Since H [] [(r 2 - 744#64, 16)] 0 heap m1 := .changes st1
    (List.forall_mem_singleton.mpr (used_part used
      (by region : Part (r 2 - 744#64, 16) (r 2 - 2098160#64, 2098160))))
  have same1 : Frozen p heap m1 := changes_frozen st1 (List.forall_mem_singleton.mpr
    (by region : Owned p.readable p.writable 8 (r 2 - 744#64, 16)).write)
  have low : (Btcd.RiscV.put (Btcd.RiscV.put q 10 24#64) 1 3064840#64) 2 - 4096#64 =
      r 2 - 5104#64 := by
    simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte, top]
    bv_omega
  refine leads_handed (leads_new (n := 24) heaps (by simp [Btcd.RiscV.put_apply])
    (by rw [low]; region) (by simp [Btcd.RiscV.put_apply]) (by decide) (by decide)
    (first.left (d := units 24) (by simpa using calls.roomy before.down.2)))
    before.down.1.host.keep fun q2 m2 top2 saves2 _ grant same2 => ?_
  rw [low] at grant
  obtain ⟨b, q10⟩ : ∃ b, q2 10 = b := ⟨_, rfl⟩
  rw [q10] at grant
  simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte] at top2 ⊢
  have fresh := (unused_grant grant).since first
  have used2 : H.Owned m2 (r 2 - 2098160#64) 2098160 := fun j lt => grant.taken _
    (first.owned used j lt)
  have own : Owned p.readable p.writable 8 (b, 24) := by
    have := granted_own (p := p) grant
    region
  have gap : Apart (b, 24) (r 2 - 2098160#64, 2098160) := fresh.apart used
  have code2 := (before.down.1.act.frozen (same1.trans same2)) .activateBest
  have list2 : q2 25 = r 2 - 752#64 := by
    rw [saves2 25 (by decide)]
    simp [Btcd.RiscV.put_apply, list]
  have place2 : q2 2 = r 2 - 1008#64 := top2.trans top
  have blank2 : readLE m2 (r 2 - 744#64) 8 = readLE m1 (r 2 - 744#64) 8 := by
    refine read_copied (keeps_copy grant.keeps (first.owned (used_part used
      (by region : Part (r 2 - 744#64, 8) (r 2 - 2098160#64, 2098160)))) ?_)
    simp only [List.forall_mem_singleton]
    region
  rv_run code2 388
  refine leads_pause (known := fun e => Changes [(b, 24), (r 2 - 752#64, 24)] m2 e ∧
    readLE e b 8 = 0#64 ∧ readLE e (b + 8#64) 8 = 0#64 ∧ readLE e (b + 16#64) 8 = 0#64 ∧
    readLE e (r 2 - 752#64) 8 = b ∧ readLE e (r 2 - 744#64) 8 = b + 24#64 ∧
    readLE e (r 2 - 736#64) 8 = b + 24#64)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro out ⟨st3, zero0, zero8, zero16, atFirst, atLast, atEdge⟩
  have usedB : H.Owned m2 b 24 := H.inside _ _ _ grant.live
  have headPart : Part (r 2 - 752#64, 24) (r 2 - 2098160#64, 2098160) := by region
  have headOwn : Owned p.readable p.writable 8 (r 2 - 752#64, 24) := by region
  have both {A : Word × Nat → Prop} (one : A (b, 24)) (two : A (r 2 - 752#64, 24)) :
      ∀ x ∈ [(b, 24), (r 2 - 752#64, 24)], A x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨one, two⟩
  have third : Since H [] [(b, 24), (r 2 - 752#64, 24)] 0 m2 out := .changes st3
    (both (A := fun x => H.Owned m2 x.1 x.2) usedB (used_part used2 headPart))
  have same3 : Frozen p m2 out := changes_frozen st3
    (both (A := fun x => Span p.writable x.1 x.2) own.write headOwn.write)
  have whole : Since H [] [(r 2 - 2098160#64, 2097152), (r 2 - 752#64, 24)] (units 24) heap
      out := by
    refine Since.less (c := 0 + units 24 + 0) (.trans (.trans (first.parts ?_) (.grant grant)
      (by simp) ?_) third (by simp) (both (A := fun x => (∃ y ∈ _, Part x y) ∨ Unused H heap x)
        (.inr fresh) (.inl ⟨_, .tail _ (.head _), .refl⟩))) (by omega)
    · exact List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩
    · exact List.forall_mem_singleton.mpr (.inl ⟨_, .head _, by region⟩)
  have same : Frozen p heap out := (same1.trans same2).trans same3
  have saves : Keeps [3, 4, 8, 9, 18, 21, 22, 23, 24, 25, 26, 27]
      (Btcd.RiscV.put (Btcd.RiscV.put q2 20 b) 19 (b + 24#64)) q := fun k mem => by
    have old : k ∈ saved := by
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
    have other : k ≠ 1 ∧ k ≠ 10 ∧ k ≠ 19 ∧ k ≠ 20 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      omega
    simp only [Btcd.RiscV.put_apply, other, reduceIte]
    rw [saves2 k old]
    simp [Btcd.RiscV.put_apply, other]
  have run' := before.down.1.since
    (o := Btcd.RiscV.put (Btcd.RiscV.put q2 20 b) 19 (b + 24#64)) whole same (by
      simp only [driveScratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, exists_eq_or_imp, exists_eq_left]
      exact ⟨.inl .refl, .inr (.inr (.inr (.inr (.inr (by region)))))⟩)
    (by simp [Btcd.RiscV.put_apply, top2]) (saves 18 (by decide)) (saves 21 (by decide))
    (saves 25 (by decide)) (by rw [saves 22 (by decide)]; exact before.down.1.cached)
  refine next _ out b run' saves (by simp [Btcd.RiscV.put_apply])
    (by simp [Btcd.RiscV.put_apply]) ?_ ?_ fresh fun a n mine one two => ?_
  · refine ⟨headOwn, third.owned (used_part used2 headPart), atFirst, ?_,
      ?_, by decide, by decide, own, .inr ⟨by decide, grant.nonzero, ?_⟩,
      (gap.mono_right headPart).symm, ?_⟩
    · rw [show r 2 - 752#64 + 8#64 = r 2 - 744#64 by bv_omega]
      exact atLast
    · rw [show r 2 - 752#64 + 16#64 = r 2 - 736#64 by bv_omega]
      exact atEdge
    · exact third.blocks _ _ (by decide) grant.nonzero grant.live (by simp)
    · intro i e at_
      match i, at_ with
      | 0, at_ => simp [recordWords] at at_; simpa [← at_] using zero0
      | 1, at_ => simp [recordWords] at at_; simpa [← at_] using zero8
      | 2, at_ => simp [recordWords] at at_; simpa [← at_] using zero16
      | k + 3, at_ => simp [recordWords] at at_
  · refine calls.settles before.down.2 whole.keeps same fun x mem y other => ?_
    have part : Part x (driveWhole r) := by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> region
    exact (before.down.1.clear y other).mono_right part
  · refine whole.copy mine ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨one, two⟩

end BtcLean.Impl.ISA.RV64.Chain
