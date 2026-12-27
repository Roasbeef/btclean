import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyPush
import BtcLean.Impl.ISA.RV64.Chain.Tip.NewList
import BtcLean.Impl.ISA.RV64.Chain.Tip.RecordCount

/-!
  # The growth of the list of connected blocks in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_growNew`: the program requests a block with twice the size and stores an empty record in
    it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a b t g E s mode code : Word}
  {c k z n o : Nat} {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock} {post : State → Prop}

/-- The number of records is a small word. -/
private theorem small_count (small : o < 2 ^ 32) : BitVec.ofNat 64 o < 4294967296#64 := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Twice the number of records. -/
private theorem double_count (small : o < 2 ^ 32) :
    (BitVec.ofNat 64 o + BitVec.ofNat 64 o).toNat = 2 * o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The size of the new block. -/
private theorem double_size (small : o < 2 ^ 32) :
    (BitVec.ofNat 64 o + BitVec.ofNat 64 o) * 24#64 = BitVec.ofNat 64 (48 * o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, double_count small, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The program does not need the largest size. -/
private theorem double_low (small : o < 2 ^ 32) :
    (BitVec.ofNat 64 o + BitVec.ofNat 64 o).toNat ≤ 384307168202282325 := by
  rw [double_count small]
  omega

/-- A store at a later offset keeps the eight bytes at an earlier one. -/
private theorem keeps_before (m : Memory) (a v : Word) {i j : Nat} (first : i + 8 ≤ j)
    (small : j < 2 ^ 32) :
    readLE (Btcd.RiscV.storeLE 8 m (a + BitVec.ofNat 64 j) v) (a + BitVec.ofNat 64 i) 8 =
      readLE m (a + BitVec.ofNat 64 i) 8 := by
  refine Btcd.RiscV.DisjointRead.read_store (fun k less => ?_) m v
  rw [BitVec.add_assoc, add_sub_add_left_eq_sub, ← BitVec.ofNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Three zero words in a row, after they have been stored. -/
private theorem three_zeros (m : Memory) (a : Word) :
    readLE (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m a 0#64)
        (a + 8#64) 0#64) (a + 16#64) 0#64) a 8 = 0#64 ∧
      readLE (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m a 0#64)
          (a + 8#64) 0#64) (a + 16#64) 0#64) (a + 8#64) 8 = 0#64 ∧
        readLE (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m a 0#64)
          (a + 8#64) 0#64) (a + 16#64) 0#64) (a + 16#64) 8 = 0#64 := by
  have zero : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have one := keeps_before (Btcd.RiscV.storeLE 8 m a 0#64) a 0#64 (i := 0) (j := 8)
    (by decide) (by decide)
  have two := keeps_before (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m a 0#64) (a + 8#64) 0#64) a
    0#64 (i := 0) (j := 16) (by decide) (by decide)
  have three := keeps_before (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m a 0#64) (a + 8#64) 0#64)
    a 0#64 (i := 8) (j := 16) (by decide) (by decide)
  rw [zero] at one two
  exact ⟨two.trans (one.trans (Btcd.RiscV.readLE_store64 _ _ _)),
    three.trans (Btcd.RiscV.readLE_store64 _ _ _), Btcd.RiscV.readLE_store64 _ _ _⟩

/-- The registers before the program requests the block. -/
private def SizeRegs (T : TipPlace) (cell : Word) (r : Nat → Word) (a g : Word) (o : Nat)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 1760#64 ∧ u 8 = BitVec.ofNat 64 (24 * o) ∧ u 9 = g ∧
    u 18 = a + BitVec.ofNat 64 (24 * o) ∧ u 20 = BitVec.ofNat 64 (48 * o) ∧ u 21 = a ∧
      u 23 = T.trace ∧ u 25 = cell ∧ Keeps [3, 4] u r

set_option maxRecDepth 65536 in
/-- The program computes the size of a block with room for twice as many records. -/
private theorem grow_count
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (later : Later p m0 mid) (regs : ApplyLast cell r g u)
    (trace : EntryVector p H T.trace a (3 * o) vs mid) (few : o < 2 ^ 32) (some : 0 < o)
    (u15 : u 15 = a + BitVec.ofNat 64 (24 * o)) (u18 : u 18 = a + BitVec.ofNat 64 (24 * o))
    (u23 : u 23 = T.trace)
    (next : ∀ q, SizeRegs T cell r a g o q →
      Leads p lib ⟨coreRV64ConnectTipBase + 3178#64, q, mid⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 2310#64, u, mid⟩ post := by
  have ⟨u2, u9, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have object := trace.object
  have first := trace.first
  have edge := trace.edge
  have most := entry.words.most.1.shown
  have inverse := entry.words.inverse.1.shown
  have mostValue := (entry.words.most.1.first later 8 (Nat.le_refl 8)).trans entry.words.most.2
  have inverseValue := (entry.words.inverse.1.first later 8 (Nat.le_refl 8)).trans
    entry.words.inverse.2
  rv_run code'
  rv_run code' 3016
  rw [record_count few]
  have small := small_count few
  have low : ¬BitVec.ofNat 64 o = 384307168202282325#64 := by bv_decide
  have ends : ¬a + BitVec.ofNat 64 (24 * o) = a := fun same =>
    place_ne (b := a) (i := 0) (j := 24 * o) (by omega) (by omega)
      ((BitVec.add_zero a).trans same.symm)
  rv_run code'
  rw [ite_eq_right low]
  rv_run code'
  rw [ite_eq_right ends]
  have value : (BitVec.ofNat 64 o).toNat = o := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have double := double_count few
  have real : ¬BitVec.ofNat 64 o + BitVec.ofNat 64 o = 0#64 := fun none => by
    have := congrArg BitVec.toNat none
    rw [double, BitVec.toNat_ofNat] at this
    omega
  rv_run code'
  rw [double, value, ite_eq_right (by omega)]
  rv_run code'
  rw [ite_eq_right real]
  rv_run code'
  rw [ite_eq_left (double_low few)]
  have size := double_size few
  rv_run code' 3178
  have bytes : a + BitVec.ofNat 64 (24 * o) - a = BitVec.ofNat 64 (24 * o) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  exact next _ ⟨by rv_fact, Eq.trans (by rv_fact) bytes, by rv_fact, by rv_fact,
    Eq.trans (by rv_fact) size, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The program requests the block and stores an empty record in it. -/
private theorem grow_new
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      (traceParts T.trace a o ++ own) n mid)
    (later : Later p m0 mid) (regs : SizeRegs T cell r a g o u)
    (trace : EntryVector p H T.trace a (3 * o) vs mid) (some : 0 < o)
    (wide : 48 * o ≤ largeLimit) (enough : n + units (48 * o) ≤ applyRoom c z)
    (next : ∀ q heap s, GrowRegs T cell r a s g o q → q 15 = a → q 14 = s →
      NewList p H T a s o vs heap →
        ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
          ((s, 48 * o) :: (traceParts T.trace a o ++ own)) (n + units (48 * o)) heap →
            Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 3066#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 3178#64, u, mid⟩ post := by
  have ⟨u2, u8, u9, u18, u20, u21, u23, u25, kept⟩ := regs
  have object := trace.object
  have code' := (entry.act.frozen later) .connectTip
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have keep := host.keep
  rv_run code'
  rv_heap (leads_new (n := 48 * o) entry.cover.heaps (some := by omega) (small := wide)
    (room := state.1.left (total := applyRoom c z) entry.ready.room enough))
      with q out same kept' grant
  have low : ∀ q ∈ [(r 2 - 1760#64 - 4096#64, 4096)], Part q (applyDeep r) :=
    List.forall_mem_singleton.mpr (by region)
  have fresh := unused_grant grant
  have gap : Apart (q 10, 48 * o) (T.trace, 24) := fresh.apart trace.taken
  have off := fresh.apart trace.block
  have block := granted_own grant
  have real : q 10 ≠ 0#64 := host.live (by
    have := owned_front block (k := 1) (by omega)
    region)
  have live := grant.live
  obtain ⟨state, still⟩ := state.grant grant same low
  have trace : EntryVector p H T.trace a (3 * o) vs out :=
    trace.kept still (.head _) (.tail _ (.head _)) (state.1.owned (b := (T.trace, 24)) (by simp))
  have ends : ¬a + BitVec.ofNat 64 (24 * o) = a := fun same =>
    place_ne (b := a) (i := 0) (j := 24 * o) (by omega) (by unfold largeLimit at wide; omega)
      ((BitVec.add_zero a).trans same.symm)
  have slot : Owned p.readable p.writable 8 (q 10 + BitVec.ofNat 64 (24 * o), 24) := by
    refine owned_record (cap := 2 * o) ?_ (by omega)
    rw [show 8 * (3 * (2 * o)) = 48 * o by omega]
    exact ⟨⟨by have := block.aligned; dsimp only at this ⊢; omega, block.read⟩, block.write⟩
  have edge : readLE out (T.trace + 16#64) 8 = a + BitVec.ofNat 64 (24 * o) :=
    trace.edge.trans (by rw [show 8 * (3 * o) = 24 * o by omega])
  have object := trace.object
  rv_run code'
  rw [ite_eq_right ends]
  rv_run code' 3066
  have part : Part (q 10 + BitVec.ofNat 64 (24 * o), 24) (q 10, 48 * o) := part_slice (by omega)
  refine leads_pause (known := fun fin => Changes [(q 10 + BitVec.ofNat 64 (24 * o), 24)] out fin ∧
    readLE fin (q 10 + BitVec.ofNat 64 (24 * o)) 8 = 0#64 ∧
      readLE fin (q 10 + BitVec.ofNat 64 (24 * o) + 8#64) 8 = 0#64 ∧
        readLE fin (q 10 + BitVec.ofNat 64 (24 * o) + 16#64) 8 = 0#64)
      ⟨by region, by
        rw [← BitVec.add_assoc (q 10), ← BitVec.add_assoc (q 10)]
        exact three_zeros _ _⟩ ?_
  rintro fin ⟨step, one, two, three⟩
  have since : Since H [] [(q 10, 48 * o)] 0 out fin :=
    .changes (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩))
      (List.forall_mem_singleton.mpr (Heap.block_owned live))
  replace trace := trace.past since (List.forall_mem_singleton.mpr gap)
    (List.forall_mem_singleton.mpr off) (by simp)
  replace state := state.stored step (List.forall_mem_singleton.mpr
    ⟨slot.write, (q 10, 48 * o), by simp, part⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  rw [show 8 * (3 * o) = 24 * o by omega] at off
  exact next _ fin (q 10) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    Eq.trans (by rv_fact) (BitVec.add_comm _ _), by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      (by rv_fact) (by rv_fact) ⟨real, block, since.blocks _ _ (by omega) real live (by simp), gap,
        off, trace, one, two, three⟩ state later

/-- The program requests a block with twice the size and stores an empty record in it. -/
theorem leads_growNew
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      (traceParts T.trace a o ++ own) n mid)
    (later : Later p m0 mid) (regs : ApplyLast cell r g u)
    (trace : EntryVector p H T.trace a (3 * o) vs mid) (some : 0 < o)
    (wide : 48 * o ≤ largeLimit) (enough : n + units (48 * o) ≤ applyRoom c z)
    (u15 : u 15 = a + BitVec.ofNat 64 (24 * o)) (u18 : u 18 = a + BitVec.ofNat 64 (24 * o))
    (u23 : u 23 = T.trace)
    (next : ∀ q heap s, GrowRegs T cell r a s g o q → q 15 = a → q 14 = s →
      NewList p H T a s o vs heap →
        ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
          ((s, 48 * o) :: (traceParts T.trace a o ++ own)) (n + units (48 * o)) heap →
            Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 3066#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 2310#64, u, mid⟩ post :=
  grow_count entry later regs trace (by unfold largeLimit at wide; omega) some u15 u18 u23
    fun _ regs => grow_new entry state later regs trace some wide enough next

end BtcLean.Impl.ISA.RV64.Chain
