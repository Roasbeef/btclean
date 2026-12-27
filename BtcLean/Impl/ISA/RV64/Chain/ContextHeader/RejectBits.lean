import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Desk

/-!
  # The rejection of wrong difficulty bits in Core on RV64

  The compiler inlined all calls of this rejection except for the constructor
  and the assignment of the strings.

  Checked claims:
  * `leads_rejectBits`: the state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u : Nat → Word} {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The block of the reason goes back. -/
private theorem dropReason {x : Text} {c : Nat} {w : Nat → Word} (cover : Cover p lib H shows)
    (host : Host p lib cell heap) (code : HeaderCode p heap)
    (desk : Desk p H (places r) (r 2 - 864#64) (r 11) (r 2 - 568#64) (r 2 - 480#64) m)
    (now : Recorded p H (places r) (r 11) 4#64 c [x] m heap) (x1 : x.at_ = r 2 - 568#64)
    (short : ShortState (r 11) heap) (rest : Rest cell r w) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 514#64, w, heap⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64) fun v out => v 8 = 0#64 ∧
        Rest cell r v ∧ Host p lib cell out ∧ HeaderCode p out ∧
          Recorded p H (places r) (r 11) 4#64 c [] m out ∧ ShortState (r 11) out) := by
  obtain ⟨w2, w23, kept⟩ := rest
  have stack := desk.stack
  have slot := desk.one
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now
  have code' := code.header .contextualCheckBlockHeader
  rcases texts.shape (x := x) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [x1] at ptr
    rv_run code' 536
    rv_run code' 536
    refine reached ⟨by rv_fact, ⟨by rv_fact, by rv_fact, by rv_keeps⟩, host, code,
      now.pop (us := []) (vs := []) desk (by rw [none]; exact .refl) (by simp), short⟩
  · rw [x1] at ptr ne size
    have some : d ≠ r 2 - 552#64 := fun eq => ne (by rw [eq]; bv_omega)
    simp only [subLiteral] at some
    rv_run code' 536
    rw [ite_eq_right some]
    rv_run code' 536
    rv_heap (leads_delete (n := cap + 1) cover.heaps (size := by
      simp only [↓readPut]
      rw [BitVec.ofNat_add])) with q out same keeps _
    rename_i gone
    have step : Since H x.blocks [below (r 2 - 864#64)] 0 heap out := by
      rw [one]
      refine (Since.release gone).parts ?_
      simp only [List.mem_singleton, exists_eq_left, forall_eq]
      region
    have code' := code.header .contextualCheckBlockHeader
    rv_run code' 536
    refine reached ⟨by rv_fact, ⟨by rv_fact, by rv_fact, by rv_keeps⟩, host, code,
      now.pop (us := []) (vs := []) desk step (by simp),
      now.short (us := []) (vs := []) desk step short⟩

set_option maxRecDepth 65536 in
/-- The block of the message goes back. -/
private theorem dropMessage {x y : Text} {c : Nat} {w : Nat → Word} (cover : Cover p lib H shows)
    (host : Host p lib cell heap) (code : HeaderCode p heap)
    (desk : Desk p H (places r) (r 2 - 864#64) (r 11) (r 2 - 568#64) (r 2 - 480#64) m)
    (now : Recorded p H (places r) (r 11) 4#64 c [y, x] m heap) (x1 : x.at_ = r 2 - 568#64)
    (y1 : y.at_ = r 2 - 480#64) (short : ShortState (r 11) heap) (rest : Rest cell r w) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 494#64, w, heap⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64) fun v out => v 8 = 0#64 ∧
        Rest cell r v ∧ Host p lib cell out ∧ HeaderCode p out ∧
          Recorded p H (places r) (r 11) 4#64 c [] m out ∧ ShortState (r 11) out) := by
  obtain ⟨w2, w23, kept⟩ := rest
  have stack := desk.stack
  have slot := desk.two
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now
  have off : ∀ u ∈ [] ++ [x], Apart (below (r 2 - 864#64)) (u.at_, 32) := by
    simpa [x1] using desk.oneGap
  have code' := code.header .contextualCheckBlockHeader
  rcases texts.shape (x := y) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [y1] at ptr
    rv_run code' 514
    exact dropReason cover host code desk (now.pop (us := []) (vs := [x]) desk
      (by rw [none]; exact .refl) off) x1 short ⟨by rv_fact, by rv_fact, by rv_keeps⟩
  · rw [y1] at ptr ne size
    have some : d ≠ r 2 - 464#64 := fun eq => ne (by rw [eq]; bv_omega)
    simp only [subLiteral] at some
    rv_run code' 514
    rw [ite_eq_right some]
    rv_run code' 514
    rv_heap (leads_delete (n := cap + 1) cover.heaps (size := by
      simp only [↓readPut]
      rw [BitVec.ofNat_add])) with q out same keeps _
    rename_i gone
    have step : Since H y.blocks [below (r 2 - 864#64)] 0 heap out := by
      rw [one]
      refine (Since.release gone).parts ?_
      simp only [List.mem_singleton, exists_eq_left, forall_eq]
      region
    exact dropReason cover host code desk (now.pop (us := []) (vs := [x]) desk step off) x1
      (now.short (us := []) (vs := [x]) desk step short)
      ⟨by rv_fact, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The rejection. -/
theorem leads_rejectBits (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (frame : Frame p lib cell r u m) (u18 : u 18 = r 11) (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 408#64, u, m⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Refused p lib H cell r 4#64 m)) := by
  have start : Texts p H (places r) 0 [] m m := .start .refl
  have desk := site.high
  have fresh := site.state
  have texts := site.texts
  have room : ∃ k, H.room m (k + 4) := room.imp fun k all => room_fewer (n := 6) all
  obtain ⟨host, code, u2, u23, kept, _⟩ := id frame
  have one := texts.text 0 12 (by decide) (b := 0x937c80#64) rfl (by decide) (by decide)
  have two := texts.text 16 23 (by decide) (b := 0x937c90#64) rfl (by decide) (by decide)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have state := desk.state
  have later : Later p m m := .refl
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (desk.reason (cell := cell) start host code.text cover.heaps cover.texts one (by decide)
      (start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (desk.message (cell := cell) now x1 host code.text cover.heaps cover.texts
    two (by decide) (now.room room 1 (by decide)))
    with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  obtain ⟨now, reason, message⟩ :=
    desk.stored now x1 y1 fresh (stores (r 11 + 4#64)) (stored _ (v := 4#64) (by decide))
  have before := fresh.message
  have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
  rv_heap (desk.reasonCopied (cell := cell) now x1 y1 (by omega) reason host code.text cover.heaps
    (now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
  have kept := step.copy taken (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
  have message : readLE out (r 11 + 40#64) 8 = r 11 + 56#64 := by rv_fact
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (desk.messageCopied (cell := cell) now x1 y1 u1 (by omega) message host code.text
    cover.heaps (now.texts.room room 1 (by decide))) with q out same keeps ⟨step, v, v1, vs, now⟩
  have mode := now.mode
  have code' := code.header .contextualCheckBlockHeader
  rv_run code' 494
  rv_run code' 494
  have short := now.short u1 v1 (by omega) (stores (r 11) (v := 1#64))
  have now := desk.recorded now x1 y1 u1 v1 (stores (r 11)) (stored _ (v := 1#64) (by decide))
  refine (dropMessage (r := r) (cell := cell) (m := m) cover host code desk now x1 y1
    short ⟨by rv_fact, by rv_fact, by rv_keeps⟩).frozen keep |>.mono ?_
  rintro ⟨_, w, fin⟩ ⟨⟨rfl, w8, now, host, code, done, short⟩, same⟩
  exact ⟨rfl, refused site frame (later.frozen same) done (by decide) w8 now host code short⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
