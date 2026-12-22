import RattleMemoryEvents
import RattleDecisions

/-!
  # Aligned user data addresses

  Segmentation in 64-bit mode checks both ends of an access. Once
  btclean's user span and natural alignment hold, Rattle reaches a single
  translation request without crossing a cache line or a page.

  Checked claims:
  * DS and SS give the same linear address for an untagged user access.
  * Each aligned four- or eight-byte operand uses one translation.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {a : Word} {n : Nat} {permit : Word → Prop} {seg : Seg} {r : Regs}

/-- Each end of a permitted nonempty word lies at a canonical address. -/
theorem canonical_range (r : Regs) (width : n = 4 ∨ n = 8)
    (span : UserSpan permit a n) : Segmentation.canonicalRange r a n = true := by
  have pos : 0 < n := by omega
  have start := (span.2 0 pos).1
  rw [BitVec.add_zero] at start
  have last := (span.2 (n-1) (by omega)).1
  exact Bool.and_eq_true_iff.mpr ⟨canonical_user r a start, canonical_user r _ last⟩

/-- In flat user mode, a segment that starts at a permitted virtual address
yields that address when checked over the full operand width. -/
theorem segment_at {off : Word} (flat : Flat r) (start : Segmentation.start r seg off = a)
    (width : n = 4 ∨ n = 8) (span : UserSpan permit a n) (kind : AccessKind) :
    Segmentation.linear r seg off n kind = .ret a := by
  rw [Segmentation.linear, flat.1]
  change Segmentation.flat r seg off n kind = _
  simp only [Segmentation.flat, flat.2.2.1, Bool.not_false, Bool.or_true, ↓reduceIte, start,
    Segmentation.checked, canonical_range r width span]

private theorem segment (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (width : n = 4 ∨ n = 8) (span : UserSpan permit a n) (kind : AccessKind) :
    Segmentation.linear r seg a n kind = .ret a := by
  have long : r.in64BitMode = true := by rw [Regs.in64BitMode, flat.1]; rfl
  have start : Segmentation.start r seg a = a := by
    rw [Segmentation.start, Regs.addressWidth, long]
    rcases ds with rfl | rfl <;> change (0 : BitVec 64) + a = a <;> simp
  exact segment_at flat start width span kind

private theorem dataAddress (e : Sem.Env) (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (width : n = 4 ∨ n = 8) (span : UserSpan permit a n) (kind : AccessKind) :
    Sem.linearAddress seg a n kind e r = .ret (a, r) := by
  have lass : Sem.checkLass seg a n kind e r = .ret ((), r) := by
    change Sem.raiseIf (Segmentation.lassViolation r _ a n) _ e r = _
    rw [Segmentation.lassViolation, flat.2.2.2]
    rfl
  unfold Sem.linearAddress
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl)]
  rw [segment flat ds width span kind]
  have check : Sem.when (kind != .execute) (Sem.checkLass seg a n kind) e r = .ret ((), r) := by
    unfold Sem.when
    split
    · exact lass
    · rfl
  rcases ds with rfl | rfl <;>
    change Prog.bind (Sem.when (kind != .execute) (Sem.checkLass _ a n kind) e r)
      (fun x => .ret (a, x.2)) = _ <;> rw [check] <;> rfl

private theorem alignedAddress {off : Word} {kind : AccessKind} {e : Sem.Env}
    (good : Sem.linearAddress seg off n kind e r = .ret (a, r))
    (aligned : a.toNat % n = 0) : Sem.linearAligned seg off n kind e r = .ret (a, r) := by
  have attempt : Sem.attempt (Sem.linearAddress seg off n kind) e r = .ret (.inr a, r) := by
    have det : Sem.detach (Sem.linearAddress seg off n kind) e r = .ret (.ret a, r) := by
      rw [Sem.detach, good]
      rfl
    unfold Sem.attempt
    rw [bind_ret _ det]
    rfl
  have check : Sem.checkAlignment a n e r = .ret ((), r) := by
    unfold Sem.checkAlignment
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), aligned]
    simp [Sem.when]
    rfl
  unfold Sem.linearAligned
  rw [bind_ret _ attempt]
  exact bind_ret (fun _ => pure a) check

private theorem physical (width : n = 4 ∨ n = 8) (aligned : a.toNat % n = 0) (kind : AccessKind) :
    Translates (Physical.locate a n ⟨kind, .user, .b64⟩) kind a n
      (fun p => .ret (List.range' p n)) := by
  have page : n ≤ pageBytes - a.toNat % pageBytes := by
    unfold pageBytes
    rcases width with rfl | rfl <;> omega
  have line : (n ≤ᵇ lineBytes - a.toNat % lineBytes) = true := by
    rw [leb_iff]
    unfold lineBytes
    rcases width with rfl | rfl <;> omega
  simp only [Physical.locate, min_eq_left page, beq_self_eq_true, ↓reduceIte,
    Physical.locateLines, line]
  exact ⟨_, rfl, fun _ _ => rfl⟩

/-- After the segment and canonicality checks, an aligned access inside
a single line needs one translation of the resulting linear address. -/
theorem locate_linear {off : Word} {kind : AccessKind} {e : Sem.Env} (flat : Flat r)
    (good : Sem.linearAddress seg off n kind e r = .ret (a, r)) (width : n = 4 ∨ n = 8)
    (aligned : a.toNat % n = 0) :
    Translates (Sem.locate seg off n kind e r) kind a n
      (fun p => .ret (List.range' p n, r)) := by
  unfold Sem.locate
  rw [bind_ret _ (alignedAddress good aligned)]
  have long : r.in64BitMode = true := by rw [Regs.in64BitMode, flat.1]; rfl
  have acc : Sem.programAccess kind e r = .ret (⟨kind, .user, .b64⟩, r) := by
    unfold Sem.programAccess
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), flat.2.1, Regs.addressWidth, long]
    rfl
  unfold Sem.locatePages
  rw [bind_ret _ acc]
  exact (physical width aligned kind).bind (fun loc => .ret (loc, r))

/-- A naturally aligned, permitted user range in DS or SS needs a
single translation. Its physical byte list starts at the supplied reply. -/
theorem locate_aligned (e : Sem.Env) (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (width : n = 4 ∨ n = 8) (span : UserSpan permit a n) (aligned : a.toNat % n = 0)
    (kind : AccessKind) :
    Translates (Sem.locate seg a n kind e r) kind a n
      (fun p => .ret (List.range' p n, r)) :=
  locate_linear flat (dataAddress e flat ds width span kind) width aligned

#assert_axioms canonical_range
#assert_axioms segment_at
#assert_axioms locate_linear
#assert_axioms locate_aligned

end BtcLean.Impl.ISA.X86.Rattle
