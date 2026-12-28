import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyMove

/-!
  # Core's `ConnectTip` on x86-64 returns the old block of the list of connected blocks

  Checked claims:
  * `leads_moveEnd`: the program returns the old block and stores the new fields of the list.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e w a s mode code : Word}
  {c k z n o : Nat} {m0 m mid base : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us : List (Word × Nat)} {f : TipPhase} {xs ys : List TipBlock}
  {h : TipBlock} {post : State → Prop}

/-- The end of the new list, as the program computes it from the size of the old one. -/
private theorem new_end (o : Nat) (some : 0 < o) (small : 24 * o < 2 ^ 63) :
    (BitVec.ofNat 64 (24 * o) + 18446744073709551592#64) >>> 3 <<< 3 + 48#64 =
      BitVec.ofNat 64 (24 * (o + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, o = j + 1 := ⟨o - 1, by omega⟩
  have less : BitVec.ofNat 64 (24 * (j + 1)) + 18446744073709551592#64 =
      BitVec.ofNat 64 (24 * j) := by
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 (24 * 1) + 18446744073709551592#64 = 0#64 by decide, BitVec.add_zero]
  have eights : (BitVec.ofNat 64 (24 * j)) >>> 3 <<< 3 = BitVec.ofNat 64 (24 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 24 * j < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [less, eights, show 24 * (j + 1 + 1) = 24 * j + 48 by omega, BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- The program returns the old block and stores the new fields of the list. -/
theorem leads_moveEnd
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (new : NewList (user p) H T a s o (recordWords (xs ++ [h])) base) (few : 48 * o ≤ largeLimit)
    (full : xs.length + 1 = o) (regs : MoveRegs r w a s o u)
    (step : Changes [(s, 24 * o)] base mid) (copy : Copy base mid s a (24 * o))
    (traced : readLE mid (r 4 - 1456#64) 8 = T.trace)
    (state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      ((s, 48 * o) :: (traceParts T.trace a o ++ applyParts r)) n mid)
    (held : f.held = some h) (refs : h.refs = 1)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → q 5 = r 4 - 8#64 → q 13 = w → Forward q →
      ApplyState p lib H C K T fs r m V R ts { i with news := i.news + 1 } mode code us
        { f with held := none } W (applyParts r) n heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 1325#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 3829#64, u, g, mid, fs⟩ post := by
  have wide := few
  unfold largeLimit at few
  have some : 0 < o := by omega
  have ⟨u4, u5, u13, u15, u14, u12, u6, u3, df⟩ := regs
  have base' : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base'] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have since : Since H [] [(s, 48 * o)] 0 base mid :=
    .changes (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩))
      (List.forall_mem_singleton.mpr (Heap.block_owned new.live))
  obtain ⟨real, block⟩ : a ≠ 0#64 ∧ H.block mid a (8 * (3 * o)) := by
    rcases new.old.live with ⟨none, _⟩ | ⟨_, real, live⟩
    · omega
    · refine ⟨real, since.blocks _ _ (by omega) real live ?_⟩
      simp
  rw [show 8 * (3 * o) = 24 * o by omega] at block
  have live : H.block mid s (48 * o) := since.blocks _ _ (by omega) new.real new.live (by simp)
  have bytes : a + BitVec.ofNat 64 (24 * o) - a = BitVec.ofNat 64 (24 * o) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have header : Owned (reads p) (writes p) 8 (T.trace, 24) := new.old.object
  have ends := new_end o some (by omega)
  x_run code'
  rw [ite_eq_right real]
  x_run code' 3866
  rw [bytes, ends]
  have deep : H.Owned mid (applyDeep r).1 (applyDeep r).2 := by
    obtain ⟨_, _, _, run⟩ := state.1
    exact run.run.node.owned _ (.head _)
  have low : H.Owned mid (applyLow r).1 (applyLow r).2 := state.owned (b := applyLow r) (by simp)
  have state := state.store (a := r 4 + 18446744073709550192#64)
    (v := s + BitVec.ofNat 64 (24 * (o + 1))) (by simp) (by region) (by region)
  obtain ⟨saved, at_s⟩ : ∃ x, x = Btcd.RiscV.storeLE 8 mid (r 4 + 18446744073709550192#64)
      (s + BitVec.ofNat 64 (24 * (o + 1))) := ⟨_, rfl⟩
  rw [← at_s] at state ⊢
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code'
  obtain ⟨called, at_c⟩ : ∃ x, x = Btcd.RiscV.storeLE 8 saved (r 4 + 18446744073709550128#64)
      4307167#64 := ⟨_, rfl⟩
  have stores : Changes [(r 4 - 1424#64, 8), (r 4 - 1488#64, 8)] mid called := by
    rw [at_c, at_s, apply_pushed,
      show r 4 + 18446744073709550192#64 = r 4 - 1424#64 by bv_decide]
    exact changes_store (changes_store (fun _ _ => rfl) .refl (.head _) _) .refl
      (.tail _ (.head _)) _
  have here : H.block called a (24 * o) := by
    refine (Heap.same stores fun q mem => ?_).2.1 ▸ block
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact used_part low (show Part (r 4 - 1424#64, 8) (applyLow r) by region)
    · exact used_part deep (show Part (r 4 - 1488#64, 8) (applyDeep r) by region)
  have pushed : readLE called (r 4 - 1488#64) 8 = 4307167#64 := by
    rw [at_c, apply_pushed]
    x_fact
  have spilled : readLE called (r 4 - 1424#64) 8 = s + BitVec.ofNat 64 (24 * (o + 1)) := by
    rw [at_c, at_s, apply_pushed,
      show r 4 + 18446744073709550192#64 = r 4 - 1424#64 by bv_decide]
    x_fact
  have kept : readLE called (r 4 - 1456#64) 8 = T.trace := by
    rw [at_c, at_s, apply_pushed,
      show r 4 + 18446744073709550192#64 = r 4 - 1424#64 by bv_decide]
    x_fact
  rw [← at_c]
  have state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      ((s, 48 * o) :: (traceParts T.trace a o ++ applyParts r)) n called := by
    have step : Changes [(r 4 - 1488#64, 8)] saved called := by
      rw [at_c, apply_pushed]
      exact changes_store (fun _ _ => rfl) .refl (.head _) _
    have below : Part (r 4 - 1488#64, 8) (applyDeep r) := by region
    have ⟨_, _, _, run⟩ := state.1
    exact state.aside (j := 0) (.changes step (List.forall_mem_singleton.mpr
        (used_part (run.run.node.owned _ (.head _)) below)))
      (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr
        (show RV64.Span (writes p) (r 4 - 1488#64) 8 by region)))
      (List.forall_mem_singleton.mpr (.inl below))
  replace state := state.perm (as := (a, 24 * o) :: (s, 48 * o) :: (T.trace, 24) :: applyParts r)
    (by
      change List.Perm ([(s, 48 * o), (T.trace, 24)] ++ (a, 8 * (3 * o)) :: applyParts r) _
      rw [show 8 * (3 * o) = 24 * o by omega]
      exact List.perm_middle)
  have apart : Apart (s, 48 * o) (applyLow r) ∧ Apart (applyDeep r) (s, 48 * o) := by
    have ⟨_, _, _, run⟩ := state.1
    exact ⟨(List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp run.off).2).2).1
        (applyLow r) (by simp),
      (run.mine (b := (s, 48 * o)) (by simp)).2 _ (.head _)⟩
  have first : Copy mid called s s (48 * o) := by
    refine changes_copy stores fun q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact apart.1.symm.mono (show Part (r 4 - 1424#64, 8) (applyLow r) by region)
    · exact apart.2.mono (show Part (r 4 - 1488#64, 8) (applyDeep r) by region)
  have before : H.block called s (48 * o) := by
    refine (Heap.same stores fun q mem => ?_).2.1 ▸ live
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact used_part low (show Part (r 4 - 1424#64, 8) (applyLow r) by region)
    · exact used_part deep (show Part (r 4 - 1488#64, 8) (applyDeep r) by region)
  clear stores at_c at_s
  have ⟨kept', _⟩ := state.base entry.ready.later
  have ⟨_, _, keep, _, _⟩ := kept'.1
  have below : Owned (reads p) (writes p) 16 (r 4 - 1488#64 - 4104#64, 4104) := by region
  have shown : Shown (reads p) 8 (r 4 - 1488#64, 8) := by region
  x_heap (leads_delete (H := H) (n := 24 * o) (small := by omega) entry.cover.heaps
    (link := by
      simp only [↓readPut]
      rw [apply_pushed, pushed, Wide.Canonical]
      decide)
    (block := here)) with q done same keeps release
  obtain ⟨state, still⟩ := state.release release (by omega) same
    (List.forall_mem_singleton.mpr (by
      change Part (r 4 + 18446744073709546032#64, 4096) (applyDeep r)
      rw [show r 4 + 18446744073709546032#64 = r 4 - 5584#64 by bv_decide]
      region))
  have mine : applyLow r ∈ (s, 48 * o) :: (T.trace, 24) :: applyParts r := by simp
  have held48 : (s, 48 * o) ∈ (s, 48 * o) :: (T.trace, 24) :: applyParts r := .head _
  have freed := still.copies _ mine
  have again : readLE done (r 4 - 1424#64) 8 = s + BitVec.ofNat 64 (24 * (o + 1)) :=
    (read_copied (fun i lt => by
      rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      exact freed (56 + i) (by dsimp only; omega))).trans spilled
  have still_kept : readLE done (r 4 - 1456#64) 8 = T.trace :=
    (read_copied (fun i lt => by
      rw [show r 4 - 1456#64 = r 4 - 1480#64 + BitVec.ofNat 64 24 by bv_decide, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      exact freed (24 + i) (by dsimp only; omega))).trans kept
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have released := Since.release release
  have there : H.block done s (48 * o) :=
    released.blocks _ _ (by omega) new.real before (List.forall_mem_singleton.mpr
      (apart_ne new.off (by omega) (by omega)))
  have owned : H.Owned done T.trace 24 := state.owned (b := (T.trace, 24)) (by simp)
  have object := new.old.object
  x_run code' 1325
  obtain ⟨fin, at_f⟩ : ∃ x, x = Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 done T.trace s) (T.trace + 8#64)
        (s + BitVec.ofNat 64 (24 * (o + 1))))
      (T.trace + 16#64) (s + BitVec.ofNat 64 (48 * o)) := ⟨_, rfl⟩
  rw [← at_f]
  have stores : Changes [(T.trace, 24)] done fin := by
    rw [at_f]
    exact changes_store (changes_store (changes_store (fun _ _ => rfl) (by region) (.head _) _)
      (by region) (.head _) _) (by region) (.head _) _
  have word0 : readLE fin T.trace 8 = s := by
    rw [at_f]
    x_fact
  have word1 : readLE fin (T.trace + 8#64) 8 = s + BitVec.ofNat 64 (24 * (o + 1)) := by
    rw [at_f]
    x_fact
  have word2 : readLE fin (T.trace + 16#64) 8 = s + BitVec.ofNat 64 (48 * o) := by
    rw [at_f]
    x_fact
  clear at_f
  have mine : H.Owned done s (48 * o) := state.owned (b := (s, 48 * o)) (by simp)
  have stored := Since.changes stores (List.forall_mem_singleton.mpr owned)
  replace state := state.stored stores (List.forall_mem_singleton.mpr
    ⟨object.write, (T.trace, 24), by simp, .refl⟩)
  have taken : H.Owned fin T.trace 24 := state.owned (b := (T.trace, 24)) (by simp)
  have off : ∀ q ∈ [(s, 48 * o)], ∀ x ∈ [] ++ [(T.trace, 24)], Apart x q :=
    List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr new.gap.symm)
  have after := stored.settled (D := [(s, 48 * o)]) (by simp)
    (List.forall_mem_singleton.mpr mine) off
  have whole : Copy mid fin s s (48 * o) := fun i lt =>
    (after.copies _ (.head _) i lt).trans ((still.copies _ held48 i lt).trans (first i lt))
  have moved : Copy base fin s a (24 * (xs ++ [h]).length) := by
    rw [List.length_append, List.length_singleton, full]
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
  have ends : s + BitVec.ofNat 64 (24 * (o + 1)) = s + BitVec.ofNat 64 (24 * o) + 24#64 := by
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  have twice : 24 * (2 * o) = 48 * o := by omega
  have trace : TraceAt (user p) H T.trace s (2 * o) (xs ++ [h]) fin := by
    have length : (xs ++ [h]).length = o := by simpa using full
    refine TraceAt.moved (E := s + BitVec.ofNat 64 (24 * o)) new.old (by omega) (by omega) moved
      (by rw [length]) one two three word0 (word1.trans ends)
      (by rw [twice]; exact word2) taken ?_ new.real ?_ ?_
    · rw [twice]
      exact ⟨⟨by have := new.own.aligned; dsimp only at this ⊢; omega, new.own.read⟩,
        new.own.write⟩
    · rw [twice]
      exact stored.blocks _ _ (by omega) new.real there (by simp)
    · rw [twice]
      exact new.gap.symm
  replace state := state.perm (as := traceParts T.trace s (2 * o) ++ applyParts r) (by
    change List.Perm _ ((T.trace, 24) :: (s, 8 * (3 * (2 * o))) :: applyParts r)
    rw [show 8 * (3 * (2 * o)) = 48 * o by omega]
    exact List.Perm.swap _ _ _)
  have final := state.give entry held refs trace
  exact next _ _ fin (by x_fact) (by x_fact) (by x_fact) (by x_fact) final

end BtcLean.Impl.ISA.X86.Chain
