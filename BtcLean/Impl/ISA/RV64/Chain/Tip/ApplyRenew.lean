import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyMove

/-!
  # The end of the growth of the list of connected blocks in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_moveEnd`: the program returns the old block and stores the new fields of the list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a g s mode code : Word}
  {c k z n o : Nat} {m0 m base mid : Memory} {r u : Nat → Word} {i : Stage}
  {V W : ChainView} {R ts us own : List (Word × Nat)} {f : TipPhase} {xs ys : List TipBlock}
  {post : State → Prop}

/-- The record behind the first `w` records that follow one. -/
private theorem record_behind (w base : Word) :
    base + (1#64 + w) * 24#64 = base + 24#64 * w + 24#64 := by
  bv_decide

/-- Three times a number, times eight, after a base. -/
private theorem records_after (w base : Word) : (w <<< 1 + w) <<< 3 + base = base + w * 24#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The program returns the old block and stores the new fields of the list. -/
theorem leads_moveEnd
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (new : NewList p H T a s o (recordWords ys) base) (few : 48 * o ≤ largeLimit) (some : 0 < o)
    (full : ys.length = o) (regs : GrowRegs T cell r a s g o u)
    (step : Changes [(s, 24 * o)] base mid) (copy : Copy base mid s a (24 * o))
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      ((s, 48 * o) :: (traceParts T.trace a o ++ own)) n mid) (later : Later p m0 mid)
    (next : ∀ q heap, ApplyLast cell r g q → TraceAt p H T.trace s (2 * o) ys heap →
      ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
        (traceParts T.trace s (2 * o) ++ own) n heap →
          Leads p lib ⟨coreRV64ConnectTipBase + 1096#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 3086#64, u, mid⟩ post := by
  have wide := few
  unfold largeLimit at few
  have ⟨u2, u9, u11, u18, u19, u20, u21, u23, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have short := entry.words.short.1.shown
  have shortValue := (entry.words.short.1.first later 8 (Nat.le_refl 8)).trans
    entry.words.short.2
  have since : Since H [] [(s, 48 * o)] 0 base mid :=
    .changes (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩))
      (List.forall_mem_singleton.mpr (Heap.block_owned new.live))
  obtain ⟨real, block⟩ : a ≠ 0#64 ∧ H.block mid a (8 * (3 * o)) := by
    rcases new.old.live with ⟨none, _⟩ | ⟨_, real, live⟩
    · omega
    · refine ⟨real, since.blocks _ _ (by omega) real live ?_⟩
      simp
  rw [show 8 * (3 * o) = 24 * o by omega] at block
  have live : H.block mid s (48 * o) :=
    since.blocks _ _ (by omega) new.real new.live (by simp)
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have keep := host.keep
  have count := record_end (a := a) (by omega : o < 2 ^ 32) some
  rv_run code' 3122
  rw [count, records_after]
  have bytes : a + BitVec.ofNat 64 (24 * o) - a = BitVec.ofNat 64 (24 * o) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rv_run code'
  rw [ite_eq_right real]
  rv_run code'
  rw [bytes]
  have parts : 8 * (3 * o) = 24 * o := by omega
  replace state := state.perm (as := (a, 24 * o) :: (s, 48 * o) :: (T.trace, 24) :: own) (by
    change List.Perm ([(s, 48 * o), (T.trace, 24)] ++ (a, 8 * (3 * o)) :: own) _
    rw [parts]
    exact List.perm_middle)
  rv_heap (leads_delete (n := 24 * o) (small := by omega) entry.cover.heaps) with q heap same kept'
    release
  obtain ⟨state, still⟩ := state.release release (by omega) same
    (List.forall_mem_singleton.mpr (by region))
  have freed := Since.release release
  have there : H.block heap s (48 * o) :=
    freed.blocks _ _ (by omega) new.real live (List.forall_mem_singleton.mpr
      (apart_ne new.off (by omega) (by omega)))
  have owned : H.Owned heap T.trace 24 := state.1.owned (b := (T.trace, 24)) (by simp)
  have mine : H.Owned heap s (48 * o) := state.1.owned (b := (s, 48 * o)) (by simp)
  have object := new.old.object
  rv_run code' 1096
  refine leads_pause (known := fun fin => Changes [(T.trace, 24)] heap fin ∧
    readLE fin T.trace 8 = s ∧
      readLE fin (T.trace + 8#64) 8 = s + BitVec.ofNat 64 (o + 1) * 24#64 ∧
        readLE fin (T.trace + 16#64) 8 = s + BitVec.ofNat 64 (48 * o))
    ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨stores, first, last, edge⟩
  have stored := Since.changes stores (List.forall_mem_singleton.mpr owned)
  replace state := state.stored stores (List.forall_mem_singleton.mpr
    ⟨object.write, (T.trace, 24), by simp, .refl⟩)
  have taken : H.Owned fin T.trace 24 := state.1.owned (b := (T.trace, 24)) (by simp)
  have apart : ∀ q ∈ [(s, 48 * o)], ∀ x ∈ [] ++ [(T.trace, 24)], Apart x q :=
    List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr new.gap.symm)
  have after := stored.settled (D := [(s, 48 * o)]) (by simp)
    (List.forall_mem_singleton.mpr mine) apart
  have whole : Copy mid fin s s (48 * o) := fun i lt =>
    (after.copies _ (.head _) i lt).trans (still.copies _ (.head _) i lt)
  have moved : Copy base fin s a (24 * ys.length) := by
    rw [full]
    exact fun i lt => (whole i (by omega)).trans (copy i lt)
  have zeros (j : Nat) (fit : j ≤ 16) :
      readLE fin (s + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 j) 8 =
        readLE base (s + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 j) 8 := by
    have far : Copy mid fin (s + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 j)
        (s + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 j) 8 := fun i lt => by
      rw [BitVec.add_assoc s, ← BitVec.ofNat_add, BitVec.add_assoc s, ← BitVec.ofNat_add]
      exact whole _ (by omega)
    refine (read_copied far).trans (read_copied (changes_copy step
      (List.forall_mem_singleton.mpr ?_)))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have small : 24 * o + j < 2 ^ 64 := by omega
    refine (Apart.behind _ ?_ ?_).symm <;>
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] <;> omega
  have one : readLE fin (s + BitVec.ofNat 64 (24 * o)) 8 = 0#64 := by
    have zero := zeros 0 (by decide)
    rw [show s + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 0 = s + BitVec.ofNat 64 (24 * o) from
      BitVec.add_zero _] at zero
    exact zero.trans new.one
  have two : readLE fin (s + BitVec.ofNat 64 (24 * o) + 8#64) 8 = 0#64 :=
    (zeros 8 (by decide)).trans new.two
  have three : readLE fin (s + BitVec.ofNat 64 (24 * o) + 16#64) 8 = 0#64 :=
    (zeros 16 (by decide)).trans new.three
  have ends : s + BitVec.ofNat 64 (o + 1) * 24#64 = s + BitVec.ofNat 64 (24 * o) + 24#64 := by
    rw [show o + 1 = 1 + o by omega, BitVec.ofNat_add, BitVec.ofNat_mul]
    exact record_behind _ _
  have twice : 24 * (2 * o) = 48 * o := by omega
  have trace : TraceAt p H T.trace s (2 * o) ys fin := by
    refine TraceAt.moved (E := s + BitVec.ofNat 64 (24 * o)) new.old (by omega) (by omega) moved
      (by rw [full]) one two three first (last.trans ends)
      (by rw [twice]; exact edge) taken ?_ new.real ?_ ?_
    · rw [twice]
      exact ⟨⟨by have := new.own.aligned; dsimp only at this ⊢; omega, new.own.read⟩,
        new.own.write⟩
    · rw [twice]
      exact stored.blocks _ _ (by omega) new.real there (by simp)
    · rw [twice]
      exact new.gap.symm
  refine next _ fin ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ trace (state.perm ?_)
  change List.Perm _ ((T.trace, 24) :: (s, 8 * (3 * (2 * o))) :: own)
  rw [show 8 * (3 * (2 * o)) = 48 * o by omega]
  exact List.Perm.swap _ _ _

end BtcLean.Impl.ISA.RV64.Chain
