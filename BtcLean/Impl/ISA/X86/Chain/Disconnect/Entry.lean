import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.CacheCalls
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Locals
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Stores

/-!
# `DisconnectBlock` reads the undo data

Checked claims:

* `UndoData.now`: the undo data at the start of the disconnection.
* `leads_entry`: the function stores its arguments and calls `UndoReadFromDisk`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Unused below_head below_less stackBelow
  taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v block index b u : Word} {r : Nat → Word} {F₀ F : List (Word × Nat)}
  {c cap frame cost : Nat} {rows : List UndoRow} {coins : UtxoSet} {spent : List (List Coin)}
  {m₀ m : Memory} {post : State → Prop}

/-- At the start no coin has moved. -/
theorem UndoData.now (h : UndoData p H u b cap rows m)
    (off : ∀ g ∈ undoDataRanges b cap rows, ∀ f ∈ F, Apart f g) :
    UndoNow p H u b cap rows F (fun k _ => k < rows.length) m where
  head := h.head
  live := h.live
  headers := h.headers
  blocks row mem := (h.coins row mem).live
  fresh k lt j more _ := (h.coins _ (List.getElem_mem lt)).rows j more
  moved k lt _ _ out := absurd lt out
  off g mem := by
    refine off g ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨row, inside, .head _⟩)
  scripts k lt j more _ g mem := off g (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨rows[k], List.getElem_mem lt, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem more, mem⟩)⟩))

/-- A step of the caller that leaves the view alone, from the call on. -/
theorem Walk.first {T : List (Word × Nat)} (ground : Ground p H r F₀ m₀)
    (view : V.holds v coins F₀ m₀) (step : Since H [] T c m₀ m) (same : Frozen (user p) m₀ m)
    (inside : ∀ q ∈ T, Part q (disconnectStack r)) : Walk V r v F₀ m₀ c F₀ coins m := by
  have wide : Part (disconnectStack r) (r 4 - 66072#64, 66080) := by
    unfold disconnectStack
    region
  have off : ∀ q ∈ [] ++ T, ∀ f ∈ F₀, Apart q f := fun q mem f here =>
    ((ground.off f here).mono_right ((inside q mem).trans wide)).symm
  have whole := step.parts (T := [disconnectStack r]) fun q mem => ⟨_, .head _, inside q mem⟩
  exact ⟨whole.beside (V.room_after view step same (by simp) off), .refl,
    V.after view step same (by simp) off, same⟩

set_option maxRecDepth 65536 in
/-- The function starts and gets the undo data of its block. -/
theorem leads_entry (host : Host p lib fs) (code : Linked p CoreDisconnectAMD64.image m₀)
    (ground : Ground p H r F₀ m₀) (view : V.holds v coins F₀ m₀) (df : Forward r)
    (manager : Shown (reads p) 8 (r 7 + 72#64, 8)) {f : Flags}
    (r6 : r 6 = block) (r2 : r 2 = index) (r1 : r 1 = v)
    (reads_ : ReadsUndo p lib H fs index spent frame cost m₀) (deep : frame ≤ 65608)
    (round : frame % 16 = 8) (room : ∃ k, V.room v m₀ (k + cost))
    (next : ∀ q g m₁ cap rows ub, rows.map (fun row => row.coins.map Prod.fst) = spent →
      UndoData p H (r 4 - 392#64) ub cap rows m₁ →
      (∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g) → Walk V r v F₀ m₀ cost F₀ coins m₁ →
      Locals r fs block index v m₀ m₁ → q 4 = r 4 - 456#64 → q 5 = r 4 - 8#64 →
      (q 0).setWidth 8 = 1#8 → Forward q →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 105#64, q, g, m₁, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase, r, f, m₀, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := ground.stack
  unfold disconnectStack at stack
  have code' := code .disconnectBlock
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 464#64, 464)] m₀ mid ∧
    Locals r fs block index v m₀ mid ∧ (readLE mid (r 4 - 392#64) 8 = 0#64 ∧
      readLE mid (r 4 - 392#64 + 8#64) 8 = 0#64 ∧ readLE mid (r 4 - 392#64 + 16#64) 8 = 0#64) ∧
    readLE mid (r 4 - 464#64) 8 = 4158313#64)
    ⟨by region, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact⟩,
      ⟨by x_fact, by x_fact, by x_fact⟩, by x_fact⟩ ?_
  rintro mid ⟨stores, locals, blank, ret⟩
  suffices go : ∀ (w : Nat → Word) (g : Flags), w 4 = r 4 - 464#64 → w 6 = r 4 - 392#64 →
      w 2 = index → w 5 = r 4 - 8#64 → Forward w →
      Leads p lib ⟨2218176#64, w, g, mid, fs⟩ post from
    go _ _ (by simp only [↓readPut]; bv_omega) (by simp only [↓readPut]; bv_omega) r2
      (by simp only [↓readPut]; bv_omega) df
  intro w g w4 w6 w2 w5 wdf
  have frameTaken : H.Owned m₀ (r 4 - 464#64) 464 := taken_part ground.taken (by region)
  have first := Since.changes (H := H) stores (by simpa using frameTaken)
  have same : Frozen (user p) m₀ mid := fun x fixed => stores x (outside_iff.mpr
    fun q mem hit => by
      obtain rfl := List.mem_singleton.mp mem
      have cell : Owned (reads p) (writes p) 8 (r 4 - 464#64, 464) := by region
      obtain ⟨i, lt, eq⟩ := hit.offset
      exact fixed (eq ▸ cell.write.2 i lt))
  have callee : Owned (reads p) (writes p) 16 (stackBelow (r 4 - 464#64) 65608) := by
    unfold stackBelow
    region
  have low : Part (r 4 - 464#64 - BitVec.ofNat 64 frame, frame + 8) (r 4 - 66072#64, 65616) := by
    have := return_part (a := r 4 - 464#64) deep
    rwa [show r 4 - 464#64 - BitVec.ofNat 64 65608 = r 4 - 66072#64 by bv_omega] at this
  have lower : Part (r 4 - 464#64 - BitVec.ofNat 64 frame, frame) (r 4 - 66072#64, 65616) :=
    fun x hit => low x (lt_trans hit (Nat.lt_add_of_pos_right (by decide)))
  have mine : H.Owned mid (r 4 - 66072#64) 66080 := fun i lt =>
    first.used _ (ground.taken i lt) (by simp [Outside])
  obtain ⟨k, roomy⟩ := room
  have call := reads_ (r := w) (f := g) same (by
      rw [w4, ret, canonical_literal (by decide)]
      trivial) wdf (by
      rw [w4]
      exact below_less (p := user p) callee deep (by omega)) (by
      rw [w4]
      region) (by
      rw [w4]
      exact taken_part mine (low.trans (by region))) (by
      rw [w6]
      region) (by
      rw [w6]
      exact taken_part mine (by region)) (by
      rw [w4, w6]
      exact (by region : Apart (r 4 - 66072#64, 65616) (r 4 - 392#64, 24)).mono low) (by
      rw [w6]
      exact blank) w2 ⟨k, by
        rw [(Heap.same stores (by simpa using frameTaken)).2.2]
        exact V.room_heap roomy⟩
  refine leads_handed call keep fun q g' heap top kept' qdf _ back same2 => ?_
  obtain ⟨al, ub, cap, rows, spentIs, undo, unused, since⟩ := back
  rw [w4, w6] at since
  rw [w6] at undo
  rw [w4, ret]
  have inside : ∀ x ∈ [(r 4 - 464#64 - BitVec.ofNat 64 frame, frame), (r 4 - 392#64, 24)],
      Part x (disconnectStack r) := by
    unfold disconnectStack
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨lower.trans (by region), by region⟩
  have start := first.parts (T := [disconnectStack r])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by unfold disconnectStack; region⟩)
  have whole := start.trans since (by simp) fun x mem => .inl ⟨_, .head _, inside x mem⟩
  rw [Nat.zero_add] at whole
  have walk : Walk V r v F₀ m₀ cost F₀ coins heap := Walk.first ground view whole
    (same.trans same2) (by simp only [List.forall_mem_singleton]; exact .refl)
  have kept : ∀ (a : Word) (n : Nat), Part (a, n) (r 4 - 456#64, 464) →
      Apart (r 4 - 392#64, 24) (a, n) → Copy mid heap a a n := fun a n part off =>
    since.copy (taken_part mine (part.trans (by region)))
      (List.forall_mem_cons.mpr ⟨((by region : Apart (r 4 - 66072#64, 65616)
        (r 4 - 456#64, 464)).mono lower).mono_right part, List.forall_mem_singleton.mpr off⟩)
  have locals' := locals.kept (kept _ _ (by region) (by region))
    (kept _ _ (by region) (by region)) (kept _ _ (by region) (by region))
    (kept _ _ (by region) (by region))
  refine next q g' heap cap rows ub spentIs undo (fun x mem => (unused x mem).since first) walk
    locals' ?_ ((kept' 5 (by decide)).trans w5) al qdf
  rw [top, w4]
  bv_omega

end BtcLean.Impl.ISA.X86.Chain
