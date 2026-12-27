import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyGrow
import BtcLean.Impl.ISA.RV64.Parse.CopyWord

/-!
  # The copy of the list of connected blocks in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_moveCopy`: the program copies the records to the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Parse (copy_word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a b t g E s mode code : Word}
  {c k z n o : Nat} {m0 m base mid heap : Memory} {r u : Nat → Word} {i : Stage}
  {V W : ChainView} {R ts us own : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock}
  {vs : List Word} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program copies one record. It has copied `l` of `o` records before. -/
private theorem move_record
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (new : NewList p H T a s o vs base) (few : 48 * o ≤ largeLimit) {l : Nat} (less : l < o)
    (regs : GrowRegs T cell r a s g o u)
    (u15 : u 15 = a + BitVec.ofNat 64 (24 * l)) (u14 : u 14 = s + BitVec.ofNat 64 (24 * l))
    (step : Changes [(s, 24 * l)] base mid) (copy : Copy base mid s a (24 * l))
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      ((s, 48 * o) :: own) n mid) (later : Later p m0 mid)
    (next : ∀ q heap, GrowRegs T cell r a s g o q → q 15 = a + BitVec.ofNat 64 (24 * (l + 1)) →
      q 14 = s + BitVec.ofNat 64 (24 * (l + 1)) → Changes [(s, 24 * (l + 1))] base heap →
        Copy base heap s a (24 * (l + 1)) → ApplyState p lib H (B xs) K T cell r m V R ts i mode
          code us f W ((s, 48 * o) :: own) n heap → Later p m0 heap →
            Leads p lib ⟨if a + BitVec.ofNat 64 (24 * o) = a + BitVec.ofNat 64 (24 * (l + 1)) then
              coreRV64ConnectTipBase + 3086#64 else coreRV64ConnectTipBase + 3066#64, q, heap⟩
                post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 3066#64, u, mid⟩ post := by
  have wide := few
  unfold largeLimit at few
  have ⟨u2, u9, u11, u18, u19, u20, u21, u23, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have from_ : Owned p.readable p.writable 8 (a + BitVec.ofNat 64 (24 * l), 24) :=
    owned_record new.old.own (by omega)
  have to_ : Owned p.readable p.writable 8 (s + BitVec.ofNat 64 (24 * l), 24) := by
    refine owned_record (cap := 2 * o) ?_ (by omega)
    rw [show 8 * (3 * (2 * o)) = 48 * o by omega]
    exact ⟨⟨by have := new.own.aligned; dsimp only at this ⊢; omega, new.own.read⟩,
      new.own.write⟩
  have gap : Apart (s + BitVec.ofNat 64 (24 * l), 24) (a + BitVec.ofNat 64 (24 * l), 24) :=
    (new.off.mono (part_slice (by omega))).mono_right (part_slice (by omega))
  have after : BitVec.ofNat 64 (24 * (l + 1)) = BitVec.ofNat 64 (24 * l) + 24#64 := by
    rw [Nat.mul_add, BitVec.ofNat_add]
  rv_run code'
  have part : Part (s + BitVec.ofNat 64 (24 * l), 24) (s, 48 * o) := part_slice (by omega)
  refine leads_pause (known := fun fin => Changes [(s + BitVec.ofNat 64 (24 * l), 24)] mid fin ∧
    readLE fin (s + BitVec.ofNat 64 (24 * l)) 8 = readLE mid (a + BitVec.ofNat 64 (24 * l)) 8 ∧
      readLE fin (s + BitVec.ofNat 64 (24 * l) + 8#64) 8 =
          readLE mid (a + BitVec.ofNat 64 (24 * l) + 8#64) 8 ∧
        readLE fin (s + BitVec.ofNat 64 (24 * l) + 16#64) 8 =
          readLE mid (a + BitVec.ofNat 64 (24 * l) + 16#64) 8)
      ⟨by region, by
        simp only [← BitVec.add_assoc]
        exact three_words _ _ _ _ _⟩ ?_
  rintro fin ⟨stored, one, two, three⟩
  have old (j : Nat) (fit : j ≤ 16) :
      readLE mid (a + BitVec.ofNat 64 (24 * l) + BitVec.ofNat 64 j) 8 =
        readLE base (a + BitVec.ofNat 64 (24 * l) + BitVec.ofNat 64 j) 8 := by
    refine read_copied (changes_copy step (List.forall_mem_singleton.mpr ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (new.off.mono (.head (by omega))).mono_right (part_slice (by omega))
  have zero := old 0 (by decide)
  rw [show a + BitVec.ofNat 64 (24 * l) + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 (24 * l) from
    BitVec.add_zero _] at zero
  have front : Copy base fin s a (24 * l) := by
    refine copy_keep copy stored (List.forall_mem_singleton.mpr ?_)
    have := slice_apart (a := s) (o := 0) (k := 24 * l) (q := 24 * l) (j := 24) (by omega)
      (by omega)
    rwa [show s + BitVec.ofNat 64 0 = s from BitVec.add_zero s] at this
  have whole : Copy base fin s a (24 * (l + 1)) := by
    rw [show 24 * (l + 1) = 24 * l + 8 + 8 + 8 by omega]
    refine copy_word (copy_word (copy_word front (one.trans zero)) ?_) ?_
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
      exact two.trans (old 8 (by decide))
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
      exact three.trans (old 16 (by decide))
  have done : Changes [(s, 24 * (l + 1))] base fin :=
    (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)).trans
      (stored.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part_slice (by omega)⟩))
  replace state := state.stored stored (List.forall_mem_singleton.mpr
    ⟨to_.write, (s, 48 * o), by simp, part⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rw [← after]
  exact next _ fin ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) done whole state
      later

/-- The loop that copies the records. The program has copied `l` of `o` records. -/
theorem leads_moveCopy
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (new : NewList p H T a s o vs base) (few : 48 * o ≤ largeLimit) {j l : Nat}
    (all : l + (j + 1) = o) (regs : GrowRegs T cell r a s g o u)
    (u15 : u 15 = a + BitVec.ofNat 64 (24 * l)) (u14 : u 14 = s + BitVec.ofNat 64 (24 * l))
    (step : Changes [(s, 24 * l)] base mid) (copy : Copy base mid s a (24 * l))
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      ((s, 48 * o) :: own) n mid) (later : Later p m0 mid)
    (next : ∀ q heap, GrowRegs T cell r a s g o q → Changes [(s, 24 * o)] base heap →
      Copy base heap s a (24 * o) → ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
        ((s, 48 * o) :: own) n heap → Later p m0 heap →
          Leads p lib ⟨coreRV64ConnectTipBase + 3086#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 3066#64, u, mid⟩ post := by
  induction j generalizing l u mid with
  | zero =>
    refine move_record entry new few (by omega) regs u15 u14 step copy state later
      fun q heap regs _ _ step copy state later => ?_
    obtain rfl : o = l + 1 := by omega
    rw [ite_eq_left rfl]
    exact next q heap regs step copy state later
  | succ j loop =>
    refine move_record entry new few (by omega) regs u15 u14 step copy state later
      fun q heap regs u15 u14 step copy state later => ?_
    unfold largeLimit at few
    rw [ite_eq_right (place_ne (b := a) (i := 24 * (l + 1)) (j := 24 * o) (by omega)
      (by omega)).symm]
    exact loop (by omega) regs u15 u14 step copy state later

end BtcLean.Impl.ISA.RV64.Chain
