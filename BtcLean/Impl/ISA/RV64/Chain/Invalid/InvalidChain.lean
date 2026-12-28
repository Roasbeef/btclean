import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Overload
import BtcLean.Impl.ISA.RV64.Chain.Invalid.FirstNote
import BtcLean.Impl.ISA.RV64.Chain.Invalid.Frame
import BtcLean.Impl.ISA.RV64.Chain.Invalid.NoteLibrary
import BtcLean.Impl.ISA.RV64.Chain.Invalid.SecondNote
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionAt
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.UintCompare
import BtcLean.Impl.ISA.RV64.WideFixed

/-!
  # Core's `InvalidChainFound` on RV64

  Core v28.0 calls this function when a block of a branch has failed. The function records the
  failed entry as the best failed one if it has more work. If the entry is on the branch of the
  best header, the tip of the active chain becomes the best header. Then it writes two messages
  into the log and checks for a long fork.

  `hs` is the branch of the best header `b`. The calls of the log and the check for a long fork
  are contracts. `W` holds the ranges that the check may change.

  Checked claims:
  * `leads_invalidChain`: the best failed entry becomes `e` if there is none or `e` has more work.
    The best header becomes the tip if `e` is on its branch. No other range changes, apart from
    the stack and the ranges `W`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {K : ChainPlace} {V : ChainView}
  {W : List (Word × Nat)} {cell e t b : Word} {hs : Branch} {r u : Nat → Word}
  {m mid heap : Memory} {c : Nat}

set_option maxRecDepth 65536 in
/-- The program checks for a long fork, and it returns. -/
private theorem found_return (host : Host p lib cell mid) (act : Linked p CoreActiveRV64.image mid)
    (notes : lib.Covers (noteLibrary H K.state W)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16720#64, 16720))
    (used : H.Owned mid (r 2 - 16720#64) 16720)
    (away : ∀ q ∈ W, Apart q (r 2 - 16720#64, 16720)) (saved : FoundSaved cell r mid mid)
    (held : FoundHeld cell K r u) (room : ∃ k, H.room mid (k + 4)) :
    Leads p lib ⟨coreRV64InvalidChainBase + 492#64, u, mid⟩ fun s =>
      s.pc = r 1 ∧ s.regs 2 = r 2 ∧ Keeps CoreSha.saved s.regs r ∧
        Since H [] ((r 2 - 16720#64, 16384) :: W) 4 mid s.mem := by
  obtain ⟨u2, u8, u19, kept⟩ := held
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := act .invalidChain
  rv_run code'
  refine leads_handed (leads_noteWarn (state := K.state) (W := W) notes
    (by simp only [↓readPut]; decide) ?_ ?_ ?_ ?_) keep fun q heap top saves _ step same => ?_
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part used (by region : Part (r 2 - 336#64 - 16384#64, 16384)
      (r 2 - 16720#64, 16720))
  · simp only [↓readPut]
  · exact room
  simp only [↓readPut] at top step saves
  have low : r 2 - 336#64 - 16384#64 = r 2 - 16720#64 := by bv_omega
  rw [low] at step
  have q2 : q 2 = r 2 - 336#64 := top
  have q19 : q 19 = cell := (saves 19 (by decide)).trans (by rv_fact)
  have still : Copy mid heap (r 2 - 104#64) (r 2 - 104#64) 104 := by
    refine step.copy (used_part used (by region : Part (r 2 - 104#64, 104)
      (r 2 - 16720#64, 16720))) fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · region
    · exact (away q mem).mono_right (by region)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := saved
  have guarded : readLE heap cell 8 = readLE mid cell 8 := Frozen.read same guardFixed
  have code' := (act.frozen same) .invalidChain
  simp only [↓readPut]
  rv_run code'
  rv_run code'
  have far : Keeps [3, 4, 25, 26, 27] q r := by
    intro j mem
    have other : j ∈ CoreSha.saved ∧ j ≠ 1 ∧ j ≠ 10 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [saves j other.1]
    simp only [Btcd.RiscV.put_apply, ite_eq_right other.2.1, ite_eq_right other.2.2, ite_self]
    exact kept j mem
  refine .done ⟨?_, ?_, ?_, step⟩ <;>
    simp only [double, Nat.reduceAdd, Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
  · exact Symbolic.even_target _ link
  · bv_omega
  · rv_keeps

set_option maxRecDepth 65536 in
/-- `InvalidChainFound` on the entry `e` returns. The best failed entry becomes `e` if there is
none or `e` has more work than it, and stays else. The best header `b` becomes the tip `t` of the
active chain if `e` is on the branch `hs` of `b`, and stays else. Apart from these two pointers,
only the stack and the ranges `W` change. -/
theorem leads_invalidChain (host : Host p lib cell m) (code : ChainCode p m)
    (act : Linked p CoreActiveRV64.image m) (heaps : lib.Covers (heapLibrary H))
    (notes : lib.Covers (noteLibrary H K.state W)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16720#64, 16720)) (self10 : r 10 = K.state)
    (failed : r 11 = e) (known : e ∈ K.known)
    (here : SelectionAt p H (r 2 - 16720#64, 16720) K V m) (tip : V.active.getLast? = some t)
    (tipKnown : t ∈ K.known) (blame : V.worst = 0#64 ∨ V.worst ∈ K.known)
    (small : (K.tree.height e).toNat < 2 ^ 31)
    (header : Owned p.readable p.writable 8 (K.chainman + 3312#64, 8))
    (headerUsed : H.Owned m (K.chainman + 3312#64) 8)
    (best : readLE m (K.chainman + 3312#64) 8 = b)
    (branch : b ≠ 0#64 → BranchAt p hs m ∧ hs ≠ [] ∧ hs.tip = b)
    (alone : ∀ q ∈ selectionParts (r 2 - 16720#64, 16720) K V,
      Apart q (K.chainman + 3312#64, 8))
    (hashes : ∀ x ∈ [e, t], ∃ h, readLE m x 8 = h ∧ h ≠ 0#64 ∧ Shown p.readable 1 (h, 32) ∧
      Apart (r 2 - 16720#64, 16720) (h, 32))
    (outside : ∀ q ∈ W, Apart q (r 2 - 16720#64, 16720) ∧ Apart q (K.chainman + 24#64, 8) ∧
      Apart q (K.chainman + 3312#64, 8))
    (constant : Shown p.readable 8 (0x93caf8#64, 8)) (room : ∃ k, H.room m (k + 44)) :
    Leads p lib ⟨coreRV64InvalidChainBase, r, m⟩
      (Handed H ⟨coreRV64InvalidChainBase, r, m⟩
        ((r 2 - 16720#64, 16720) :: (K.chainman + 24#64, 8) :: (K.chainman + 3312#64, 8) :: W)
        fun _ fin =>
          readLE fin (K.chainman + 24#64) 8 =
              (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
                else V.worst) ∧
            readLE fin (K.chainman + 3312#64) 8 =
              (if b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
                  (hs.below (K.tree.height e).toNat).tip = e then t else b)) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have used : H.Owned m (r 2 - 16720#64) 16720 := here.used _ (.head _)
  have entryE := here.entries e known
  have clearE := here.below.2.2.2.2.2 e known
  have code' := act .invalidChain
  have member (x : Word) (hx : x ∈ K.known) :
      (x, 152) ∈ selectionParts (r 2 - 16720#64, 16720) K V :=
    .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
  have still (mid : Memory) (c : Nat) (h : Since H [] [(r 2 - 16720#64, 16720),
      (K.chainman + 24#64, 8), (K.chainman + 3312#64, 8)] c m mid) :
      Copy m mid (K.state + 72#64) (K.state + 72#64) 32 ∧
        Copy m mid V.array V.array (8 * V.active.length) ∧
          ∀ x ∈ K.known, Copy m mid x x 152 := by
    have fromFields := List.pairwise_cons.mp (List.pairwise_cons.mp here.apart).2
    have fromArray := List.pairwise_cons.mp fromFields.2
    refine ⟨h.copy (here.used _ (.tail _ (.head _))) ?_,
      h.copy (here.used _ (.tail _ (.tail _ (.head _)))) ?_,
      fun x hx => h.copy (here.used _ (member x hx)) ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨here.below.1, (fromFields.1 _ (.tail _ (.head _))).symm,
        (alone _ (.tail _ (.head _))).symm⟩
    · exact ⟨here.below.2.1, (fromArray.1 _ (.head _)).symm,
        (alone _ (.tail _ (.tail _ (.head _)))).symm⟩
    · exact ⟨here.below.2.2.2.2.2 x hx, here.beside.2.2.1 x hx, (alone _ (member x hx)).symm⟩
  have last0 : V.active.length - 1 < V.active.length ∧
      V.active[V.active.length - 1]? = some t := by
    rw [List.getLast?_eq_getElem?] at tip
    exact ⟨(List.getElem?_eq_some_iff.mp tip).1, tip⟩
  have item0 := here.items _ _ last0.2
  have fields := here.fields
  have manager := here.chainman
  have worstWas := here.worst
  have worstSlot := here.slot
  have clearWorst := here.below.2.2.1
  have clearFields := here.below.1
  have apartFields : Apart (K.chainman + 24#64, 8) (K.state + 72#64, 32) :=
    ((List.pairwise_cons.mp (List.pairwise_cons.mp here.apart).2).1 _ (.tail _ (.head _))).symm
  have start : PLift (Host p lib cell m ∧ ChainCode p m ∧ Linked p CoreActiveRV64.image m) :=
    ⟨host, code, act⟩
  rv_run code'
  refine leads_pause (known := fun m1 => Changes [(r 2 - 104#64, 104)] m m1 ∧
    FoundSaved cell r m m1) ⟨by region, by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact⟩ ?_
  rintro m1 ⟨st1, saved1⟩
  have own1 : H.Owned m (r 2 - 104#64) 104 :=
    used_part used (by region : Part (r 2 - 104#64, 104) (r 2 - 16720#64, 16720))
  have h1 : Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8)] 0 m m1 :=
    (Since.changes st1 (List.forall_mem_singleton.mpr own1)).parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have f1 : Frozen p m m1 := changes_frozen st1 (List.forall_mem_singleton.mpr
    (by have := stack; region : Owned p.readable p.writable 8 (r 2 - 104#64, 104)).write)
  have worstUsed : H.Owned m (K.chainman + 24#64) 8 :=
    here.used _ (.tail _ (.tail _ (.tail _ (.head _))))
  have worst1 : readLE m1 (K.chainman + 24#64) 8 = V.worst := by
    have : Copy m m1 (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
      changes_copy st1 (List.forall_mem_singleton.mpr (clearWorst.mono (by region)))
    rv_fact
  suffices merged : ∀ q mid, q 2 = r 2 - 336#64 → q 8 = K.state → q 9 = e → q 19 = cell →
      q 15 = K.chainman → Keeps [3, 4, 25, 26, 27] q r →
      Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8)] 0 m mid → Frozen p m mid →
      FoundSaved cell r m mid →
      readLE mid (K.chainman + 24#64) 8 =
        (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
          else V.worst) →
      Leads p lib ⟨coreRV64InvalidChainBase + 74#64, q, mid⟩
        (Handed H ⟨coreRV64InvalidChainBase, r, m⟩
          ((r 2 - 16720#64, 16720) :: (K.chainman + 24#64, 8) :: (K.chainman + 3312#64, 8) :: W)
          fun _ fin =>
            readLE fin (K.chainman + 24#64) 8 =
                (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
                  else V.worst) ∧
              readLE fin (K.chainman + 3312#64) 8 =
                (if b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
                    (hs.below (K.tree.height e).toNat).tip = e then t else b)) by
    have host1 := start.down.1.frozen f1
    have codeU := start.down.2.1.uint.frozen f1
    have code1 := (start.down.2.2.frozen f1) .invalidChain
    suffices stored : ∀ q mid, q 2 = r 2 - 336#64 → q 8 = K.state → q 9 = e → q 19 = cell →
        q 15 = K.chainman → Keeps [3, 4, 25, 26, 27] q r →
        Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8)] 0 m mid → Frozen p m mid →
        FoundSaved cell r m mid → (V.worst = 0#64 ∨ K.tree.ranks.work V.worst <
          K.tree.ranks.work e) →
        Leads p lib ⟨coreRV64InvalidChainBase + 72#64, q, mid⟩
          (Handed H ⟨coreRV64InvalidChainBase, r, m⟩
            ((r 2 - 16720#64, 16720) :: (K.chainman + 24#64, 8) :: (K.chainman + 3312#64, 8) :: W)
            fun _ fin =>
              readLE fin (K.chainman + 24#64) 8 =
                  (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
                    else V.worst) ∧
                readLE fin (K.chainman + 3312#64) 8 =
                  (if b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
                      (hs.below (K.tree.height e).toNat).tip = e then t else b)) by
      refine leads_branch (fun zero => ?_) fun nonzero => ?_
      · exact stored _ _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
          (by rv_keeps) h1 f1 saved1 (.inl zero)
      · have before : PLift (Frozen p m m1 ∧
            Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8)] 0 m m1 ∧
            FoundSaved cell r m m1) := ⟨f1, h1, saved1⟩
        have known_ : V.worst ∈ K.known := blame.resolve_left nonzero
        have entryW := here.entries _ known_
        have shownW := (here.worstAt nonzero).1
        have clearW := (here.worstAt nonzero).2
        have shownE : Shown p.readable 4 (e + 40#64, 32) := by
          have := entryE.shown
          region
        have workE : number m1 (e + 40#64) 32 = K.tree.ranks.work e := by
          have : Copy m m1 (e + 40#64) (e + 40#64) 32 :=
            changes_copy st1 (List.forall_mem_singleton.mpr (clearE.mono_right (by region)
              |>.mono (by region)))
          rw [this.number, entryE.rank.work]
        have workW : number m1 (V.worst + 40#64) 32 = K.tree.ranks.work V.worst := by
          have : Copy m m1 (V.worst + 40#64) (V.worst + 40#64) 32 :=
            changes_copy st1 (List.forall_mem_singleton.mpr (clearW.mono (by region)))
          rw [this.number, entryW.rank.work]
        rv_run code1
        rv_call (leads_uintCompare (cell := cell)) with q1 m1' changes1 result
        obtain ⟨f0, h0, saved0⟩ := before.down
        have own1' : H.Owned m1 (r 2 + 18446744073709551280#64 - 32#64) 32 :=
          used_part (h0.owned used) (by region : Part (r 2 + 18446744073709551280#64 - 32#64, 32)
            (r 2 - 16720#64, 16720))
        have h1' : Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8)] 0 m m1' :=
          h0.trans (Since.changes changes1 (List.forall_mem_singleton.mpr own1')) (by simp)
            (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, by region⟩))
        have saved1' : FoundSaved cell r m m1' := saved0.copied
          (changes_copy changes1 (List.forall_mem_singleton.mpr (by region)))
        have worst1' : readLE m1' (K.chainman + 24#64) 8 = V.worst := by
          have : Copy m1 m1' (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
            changes_copy changes1 (List.forall_mem_singleton.mpr (clearWorst.mono (by region)))
          rv_fact
        have chainman1' : readLE m1' (K.state + 80#64) 8 = K.chainman := by
          have copy : Copy m m1' (K.state + 72#64) (K.state + 72#64) 32 :=
            h1'.copy (here.used _ (.tail _ (.head _))) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              exact ⟨clearFields, apartFields⟩)
          have := read_copied (copy_slice (o := 8) (k := 8) copy (by decide))
          rw [show K.state + 72#64 + BitVec.ofNat 64 8 = K.state + 80#64 by bv_omega] at this
          exact this.trans manager
        have code1' := (start.down.2.2.frozen ‹Frozen p m m1'›) .invalidChain
        rv_run code1' 72
        have same : FoundSaved cell r m m1' := saved1'
        refine leads_branch (fun less => ?_) fun more => ?_
        · rw [workE, workW] at less
          have not_ : ¬K.tree.ranks.work V.worst < K.tree.ranks.work e := fun lt =>
            absurd ((order_more_iff _ _).mpr lt) (not_lt.mpr less)
          exact merged _ _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
            (by rv_keeps) h1' ‹Frozen p m m1'› same
            (by rw [ite_eq_right (not_or.mpr ⟨nonzero, not_⟩)]; exact worst1')
        · rw [workE, workW] at more
          exact stored _ _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
            (by rv_keeps) h1' ‹Frozen p m m1'› same
            (.inr ((order_more_iff _ _).mp (not_le.mp more)))
    intro q mid q2 q8 q9 q19 q15 kept' h f saved0 cond
    have before : PLift (Frozen p m mid ∧
        Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8)] 0 m mid ∧
        FoundSaved cell r m mid) := ⟨f, h, saved0⟩
    have code2 := (start.down.2.2.frozen f) .invalidChain
    rv_run code2 74
    refine leads_pause (known := fun m2 => Changes [(K.chainman + 24#64, 8)] mid m2 ∧
      readLE m2 (K.chainman + 24#64) 8 = e) ⟨by region, by rv_fact⟩ ?_
    rintro m2 ⟨st2, worst2⟩
    obtain ⟨f', h', saved'⟩ := before.down
    have h2 : Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8)] 0 m m2 :=
      h'.trans (Since.changes st2 (List.forall_mem_singleton.mpr (h'.owned worstUsed))) (by simp)
        (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩))
    have f2 : Frozen p m m2 := f'.trans (changes_frozen st2
      (List.forall_mem_singleton.mpr worstSlot.write))
    have saved2 : FoundSaved cell r m m2 := saved'.copied
      (changes_copy st2 (List.forall_mem_singleton.mpr (clearWorst.symm.mono_right (by region))))
    exact merged _ _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_keeps) h2 f2 saved2 (by rw [ite_eq_left cond]; exact worst2)
  intro q mid q2 q8 q9 q19 q15 kept' h f saved0 worst
  have headerClear : Apart (K.chainman + 24#64, 8) (K.chainman + 3312#64, 8) :=
    alone _ (.tail _ (.tail _ (.tail _ (.head _))))
  have header0 : readLE mid (K.chainman + 3312#64) 8 = b := by
    have : Copy m mid (K.chainman + 3312#64) (K.chainman + 3312#64) 8 :=
      h.copy headerUsed (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨alone _ (.head _), headerClear⟩)
    rv_fact
  have entryCopy : Copy m mid e e 152 := h.copy (here.used _ (member e known)) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨clearE, here.beside.2.2.1 e known⟩)
  have height0 : readLE mid (e + 24#64) 4 = K.tree.height e := by
    rw [← entryE.height]
    exact read_copied (copy_slice (o := 24) (k := 4) entryCopy (by decide))
  have h' : Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8),
      (K.chainman + 3312#64, 8)] 0 m mid :=
    h.parts fun q mem => ⟨q, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl), .refl⟩
  have codeM := (start.down.2.2.frozen f) .invalidChain
  suffices done : ∀ q mid, q 2 = r 2 - 336#64 → q 8 = K.state → q 9 = e → q 19 = cell →
      Keeps [3, 4, 25, 26, 27] q r → Since H [] [(r 2 - 16720#64, 16720),
        (K.chainman + 24#64, 8), (K.chainman + 3312#64, 8)] 0 m mid → Frozen p m mid →
      FoundSaved cell r m mid → readLE mid (K.chainman + 24#64) 8 =
        (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
          else V.worst) →
      readLE mid (K.chainman + 3312#64) 8 =
        (if b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
            (hs.below (K.tree.height e).toNat).tip = e then t else b) →
      Leads p lib ⟨coreRV64InvalidChainBase + 94#64, q, mid⟩
        (Handed H ⟨coreRV64InvalidChainBase, r, m⟩
          ((r 2 - 16720#64, 16720) :: (K.chainman + 24#64, 8) :: (K.chainman + 3312#64, 8) :: W)
          fun _ fin =>
            readLE fin (K.chainman + 24#64) 8 =
                (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
                  else V.worst) ∧
              readLE fin (K.chainman + 3312#64) 8 =
                (if b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
                    (hs.below (K.tree.height e).toNat).tip = e then t else b)) by
    have at3312 : K.chainman + 4096#64 - 784#64 = K.chainman + 3312#64 := by bv_omega
    rv_run codeM
    refine leads_branch (fun zero => ?_) fun nonzero => ?_
    · have none : ¬(b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
          (hs.below (K.tree.height e).toNat).tip = e) := fun both => both.1 zero
      exact done _ _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) h' f
        saved0 worst (by rw [ite_eq_right none]; exact header0)
    · obtain ⟨chain0, some, tip_⟩ := branch nonzero
      have atTip : b = hs.tip := tip_.symm
      have chainM := chain0.frozen f
      have hostM := start.down.1.frozen f
      have headerM := start.down.2.1.header.frozen f
      have indexM := start.down.2.1.index.frozen f
      have shownHeight : Shown p.readable 4 (e + 24#64, 4) := by
        have := entryE.shown
        region
      have target : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (e + 24#64) 4)) =
          BitVec.ofNat 64 (K.tree.height e).toNat := by
        have low : (K.tree.height e).toNat % 2 ^ 32 = (K.tree.height e).toNat :=
          Nat.mod_eq_of_lt (by omega)
        have positive : (BitVec.setWidth 32 (K.tree.height e)).msb = false := by
          rw [BitVec.msb_eq_decide, BitVec.toNat_setWidth, low]
          exact decide_eq_false (by omega)
        rw [entryE.height, BitVec.signExtend_eq_setWidth_of_msb_false positive]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, low, BitVec.toNat_ofNat]
      rv_run codeM
      rw [target]
      rv_call (leads_ancestorOf (es := hs) (h := (K.tree.height e).toNat) (cell := cell))
        with q1 mid1 changes1 found
      have step : Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8),
          (K.chainman + 3312#64, 8)] 0 mid mid1 :=
        (Since.changes changes1 (List.forall_mem_singleton.mpr (used_part (h'.owned used)
          (by region : Part (r 2 - 336#64 - 32#64, 32) (r 2 - 16720#64, 16720))))).parts
          (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
      have h1' := h'.trans step (by simp) fun q mem => .inl ⟨q, mem, .refl⟩
      have saved1' : FoundSaved cell r m mid1 := saved0.copied
        (changes_copy changes1 (List.forall_mem_singleton.mpr (by region)))
      have worst1' : readLE mid1 (K.chainman + 24#64) 8 =
          (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
            else V.worst) := by
        have : Copy mid mid1 (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
          changes_copy changes1 (List.forall_mem_singleton.mpr (clearWorst.mono (by region)))
        rv_fact
      have header1 : readLE mid1 (K.chainman + 3312#64) 8 = b := by
        have : Copy mid mid1 (K.chainman + 3312#64) (K.chainman + 3312#64) 8 :=
          changes_copy changes1 (List.forall_mem_singleton.mpr
            ((alone _ (.head _)).mono (by region)))
        rv_fact
      have code1' := (start.down.2.2.frozen ‹Frozen p m mid1›) .invalidChain
      have present : e ≠ 0#64 := host.live (by
        have := entryE.shown
        region : Shown p.readable 1 (e, 1))
      by_cases on : q1 10 = e
      · have both : b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
            (hs.below (K.tree.height e).toNat).tip = e := by
          rw [found] at on
          split_ifs at on with low
          · exact ⟨nonzero, low, on⟩
          · exact absurd on.symm present
        have before : PLift (Frozen p m mid1) := ⟨‹Frozen p m mid1›⟩
        have copies := still mid _ h'
        have readField (o : Nat) (fit : o + 8 ≤ 32) :
            readLE mid (K.state + 72#64 + BitVec.ofNat 64 o) 8 =
              readLE m (K.state + 72#64 + BitVec.ofNat 64 o) 8 :=
          read_copied (copy_slice (o := o) (k := 8) copies.1 fit)
        have firstM : readLE mid (K.state + 88#64) 8 = V.array := by
          have := readField 16 (by decide)
          rw [show K.state + 72#64 + BitVec.ofNat 64 16 = K.state + 88#64 by bv_omega] at this
          exact this.trans here.first
        have lastM : readLE mid (K.state + 96#64) 8 =
            V.array + BitVec.ofNat 64 (8 * V.active.length) := by
          have := readField 24 (by decide)
          rw [show K.state + 72#64 + BitVec.ofNat 64 24 = K.state + 96#64 by bv_omega] at this
          exact this.trans here.last
        have chainmanM : readLE mid (K.state + 80#64) 8 = K.chainman := by
          have := readField 8 (by decide)
          rw [show K.state + 72#64 + BitVec.ofNat 64 8 = K.state + 80#64 by bv_omega] at this
          exact this.trans manager
        have one := last0.1
        have short := here.short
        have itemM : readLE mid (V.array + BitVec.ofNat 64 (8 * (V.active.length - 1))) 8 = t :=
          (read_copied (copy_slice (o := 8 * (V.active.length - 1)) (k := 8) copies.2.1
            (by omega))).trans item0
        have shownItem : Shown p.readable 8
            (V.array + BitVec.ofNat 64 (8 * (V.active.length - 1)), 8) := by
          refine ⟨?_, (shown_slice here.array (o := 8 * (V.active.length - 1)) (k := 8)
            (by omega)).read⟩
          have : V.array.toNat % 8 = 0 := here.array.aligned
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have fuller : BitVec.ofNat 64 (8 * V.active.length) ≠ 0#64 := by
          intro zero
          have size := congrArg BitVec.toNat zero
          simp only [BitVec.toNat_ofNat] at size
          omega
        have tail_ : V.array + BitVec.ofNat 64 (8 * V.active.length) - 8#64 =
            V.array + BitVec.ofNat 64 (8 * (V.active.length - 1)) := by
          have : BitVec.ofNat 64 (8 * V.active.length) =
              BitVec.ofNat 64 (8 * (V.active.length - 1)) + 8#64 := by
            rw [show 8 * V.active.length = 8 * (V.active.length - 1) + 8 from by omega,
              BitVec.ofNat_add]
          rw [this]
          bv_omega
        rv_run code1' 94
        refine leads_branch (fun _ => ?_) fun differ =>
          absurd (on.symm.trans found) differ
        rv_run code1' 94
        refine leads_branch (fun same => absurd same (by
          intro eq
          exact fuller (by bv_omega))) fun _ => ?_
        have slot : Owned p.readable p.writable 8
            (4096#64 + (K.chainman + 18446744073709550832#64), 8) := by
          rw [show 4096#64 + (K.chainman + 18446744073709550832#64) = K.chainman + 3312#64 by
            bv_omega]
          exact header
        rv_run code1' 94
        have place : V.array + (V.array + BitVec.ofNat 64 (8 * V.active.length) - V.array +
            18446744073709551608#64) =
              V.array + BitVec.ofNat 64 (8 * (V.active.length - 1)) := by
          rw [← tail_]
          bv_omega
        have item1 : readLE mid1 (V.array + BitVec.ofNat 64 (8 * (V.active.length - 1))) 8 = t :=
          (read_copied (copy_slice (o := 8 * (V.active.length - 1)) (k := 8)
            (still mid1 _ h1').2.1 (by omega))).trans item0
        rw [place, item1, show 4096#64 + (K.chainman + 18446744073709550832#64) =
          K.chainman + 3312#64 by bv_omega]
        refine leads_pause (known := fun m2 => Changes [(K.chainman + 3312#64, 8)] mid1 m2 ∧
          readLE m2 (K.chainman + 3312#64) 8 = t) ⟨by region, by rv_fact⟩ ?_
        rintro m2 ⟨st2, header2⟩
        have h2 := h1'.trans (Since.changes st2
          (List.forall_mem_singleton.mpr (h1'.owned headerUsed))) (by simp)
          (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.tail _ (.head _)), .refl⟩))
        have f2 : Frozen p m m2 := before.down.trans (changes_frozen st2
          (List.forall_mem_singleton.mpr header.write))
        have saved2 : FoundSaved cell r m m2 := saved1'.copied
          (changes_copy st2 (List.forall_mem_singleton.mpr
            ((alone _ (.head _)).symm.mono_right (by region))))
        have worst2 : readLE m2 (K.chainman + 24#64) 8 =
            (if V.worst = 0#64 ∨ K.tree.ranks.work V.worst < K.tree.ranks.work e then e
              else V.worst) := by
          have : Copy mid1 m2 (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
            changes_copy st2 (List.forall_mem_singleton.mpr headerClear.symm)
          rv_fact
        exact done _ _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) h2 f2
          saved2 worst2 (by rw [ite_eq_left both]; exact header2)
      · have not_ : ¬(b ≠ 0#64 ∧ (K.tree.height e).toNat < hs.length ∧
            (hs.below (K.tree.height e).toNat).tip = e) := fun both => on (by
          rw [found]
          simp only [both.2.1, reduceIte]
          exact both.2.2)
        rv_run code1' 94
        refine leads_branch (fun taken => absurd (found.trans taken.symm) on) fun _ => ?_
        exact done _ _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) h1'
          ‹Frozen p m mid1› saved1' worst1' (by rw [ite_eq_right not_]; exact header1)
  intro q mid q2 q8 q9 q19 kept' h f saved0 worst header
  obtain ⟨he, hashE, nonzeroE, digestE, apartE⟩ := hashes e (.head _)
  obtain ⟨ht, hashT, nonzeroT, digestT, apartT⟩ := hashes t (.tail _ (.head _))
  have entryT := here.entries t tipKnown
  have entryAt (x : Word) (hx : x ∈ K.known) (c : Nat) (heap : Memory)
      (step : Since H [] [(r 2 - 16720#64, 16720), (K.chainman + 24#64, 8),
        (K.chainman + 3312#64, 8)] c m heap) : readLE heap x 8 = readLE m x 8 := by
    have := read_copied (copy_slice (o := 0) (k := 8) ((still heap c step).2.2 x hx) (by decide))
    simpa only [BitVec.add_zero] using this
  refine leads_firstNote (cell := cell) (e := e) (h := he) (start.down.1.frozen f)
    (start.down.2.2.frozen f) notes
    heaps stack (h.owned used) entryE.shown ((entryAt e known _ _ h).trans hashE) nonzeroE
    digestE apartE constant ⟨q2, q8, q19, kept'⟩ q9 (h.left (c := 0) (d := 20) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k + 24, by rwa [show k + 24 + (0 + 20) = k + 44 from by omega]⟩))
    fun q1 m1 step1 same1 held1 time1 hex1 short1 long1 => ?_
  have h1 := h.trans step1 (by simp) fun x mem => .inl ⟨_, .head _, by
    rcases List.mem_singleton.mp mem with rfl
    region⟩
  have f1 : Frozen p m m1 := f.trans same1
  have copies := still m1 _ h1
  have readField (o : Nat) (fit : o + 8 ≤ 32) :
      readLE m1 (K.state + 72#64 + BitVec.ofNat 64 o) 8 =
        readLE m (K.state + 72#64 + BitVec.ofNat 64 o) 8 :=
    read_copied (copy_slice (o := o) (k := 8) copies.1 fit)
  have first1 : readLE m1 (K.state + 88#64) 8 = V.array := by
    have := readField 16 (by decide)
    rw [show K.state + 72#64 + BitVec.ofNat 64 16 = K.state + 88#64 by bv_omega] at this
    exact this.trans here.first
  have last1 : readLE m1 (K.state + 96#64) 8 =
      V.array + BitVec.ofNat 64 (8 * V.active.length) := by
    have := readField 24 (by decide)
    rw [show K.state + 72#64 + BitVec.ofNat 64 24 = K.state + 96#64 by bv_omega] at this
    exact this.trans here.last
  have one := last0.1
  have short := here.short
  have item1 : readLE m1 (V.array + BitVec.ofNat 64 (8 * (V.active.length - 1))) 8 = t :=
    (read_copied (copy_slice (o := 8 * (V.active.length - 1)) (k := 8) copies.2.1
      (by omega))).trans item0
  have shownItem : Shown p.readable 8
      (V.array + BitVec.ofNat 64 (8 * (V.active.length - 1)), 8) := by
    refine ⟨?_, (shown_slice here.array (o := 8 * (V.active.length - 1)) (k := 8)
      (by omega)).read⟩
    have : V.array.toNat % 8 = 0 := here.array.aligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have fieldsPart : Part (K.state + 88#64, 16) (K.state + 72#64, 32) := by region
  have fieldsShown : Shown p.readable 8 (K.state + 88#64, 16) := by
    have := here.fields
    region
  refine leads_secondNote (cell := cell) (t := t) (h := ht) (array := V.array)
    (n := V.active.length) (start.down.1.frozen f1) (start.down.2.2.frozen f1) notes heaps stack
      (h1.owned used)
    fieldsShown (used_part (h1.owned (here.used _ (.tail _ (.head _)))) fieldsPart)
    (here.below.1.mono_right fieldsPart) first1 last1 (by omega) short shownItem item1
    (host.live (by
      have := entryT.shown
      region : Shown p.readable 1 (t, 1)))
    entryT.shown ((entryAt t tipKnown _ _ h1).trans hashT) nonzeroT digestT apartT held1 time1
    hex1 short1 long1 (h1.left (c := 20) (d := 20) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k + 4, by rwa [show k + 4 + (20 + 20) = k + 44 from by omega]⟩))
    fun q2' m2 step2 same2 held2 => ?_
  have both := step1.within step2 (List.forall_mem_singleton.mpr .refl)
  have h2 := h1.trans step2 (by simp) fun x mem => .inl ⟨_, .head _, by
    rcases List.mem_singleton.mp mem with rfl
    region⟩
  have f2 : Frozen p m m2 := f1.trans same2
  have saved2 : FoundSaved cell r m2 m2 := by
    have stays := (saved0.since step1 (h.owned used)).since step2 (h1.owned used)
    have guarded : readLE m2 cell 8 = readLE m cell 8 := Frozen.read f2 guardFixed
    rw [FoundSaved, guarded]
    exact stays
  refine (found_return (cell := cell) (start.down.1.frozen f2) (start.down.2.2.frozen f2) notes
    link stack
    (h2.owned used) (fun x mem => (outside x mem).1) saved2 held2 (h2.left (c := 40) (d := 4) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k, by rwa [show k + (40 + 4) = k + 44 from by omega]⟩))).mono ?_
  rintro ⟨pc, regs, fin⟩ ⟨at_, top, keeps, last⟩
  have tail_ : Since H [] ((r 2 - 16720#64, 16720) :: W) 44 mid fin := by
    refine Since.trans (both.parts (List.forall_mem_singleton.mpr
      ⟨(r 2 - 16720#64, 16720), .head _, by region⟩)) last (by simp) fun x mem => .inl ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, by region⟩
    · exact ⟨x, .tail _ mem, .refl⟩
  have whole : Since H [] ((r 2 - 16720#64, 16720) :: (K.chainman + 24#64, 8) ::
      (K.chainman + 3312#64, 8) :: W) 44 m fin := by
    refine (Since.trans (h.parts fun x mem => ⟨x, ?_, .refl⟩) tail_ (by simp)
      fun x mem => .inl ⟨x, ?_, .refl⟩).less (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with rfl | rfl | rfl <;> simp
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact .tail _ (.tail _ (.tail _ mem))
  refine ⟨⟨at_, top, keeps⟩, whole.keeps, ?_, ?_⟩
  · have : Copy mid fin (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
      tail_.copy (h.owned worstUsed) fun x mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact clearWorst
        · exact (outside x mem).2.1
    rw [← worst]
    have same := read_copied (copy_slice (o := 0) (k := 8) this (by decide))
    simpa only [BitVec.add_zero] using same
  · have : Copy mid fin (K.chainman + 3312#64) (K.chainman + 3312#64) 8 :=
      tail_.copy (h.owned headerUsed) fun x mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact alone _ (.head _)
        · exact (outside x mem).2.2
    rw [← header]
    have same := read_copied (copy_slice (o := 0) (k := 8) this (by decide))
    simpa only [BitVec.add_zero] using same

end BtcLean.Impl.ISA.RV64.Chain
