import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.RejectEnd

/-!
  # The rejection of an old version in Core on RV64

  This rejection prints the version into both strings.

  Checked claims:
  * `leads_rejectVersion`: the state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a code : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u w : Nat → Word} {shows : Nat → Prop} {y z : Text} {c : Nat}

/-- A call that prints the version into the string at `d`. -/
private theorem print {d : Word} {ts : List Text} (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (h : Texts p H (places r) c ts m heap)
    (texts : Constant p coreRV64HeaderContextTextsBase coreRV64HeaderContextTexts heap)
    (room : ∃ k, H.room heap (k + 4)) (own : Owned p.readable p.writable 8 (d, 32))
    (inside : Part (d, 32) (r 2 - 864#64, 864)) (below : Part (d, 32) (r 2 - 17248#64, 17144))
    (gap : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (r 2 - 17248#64, 16384) (t.at_, 32))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 864#64) (w10 : w 10 = d)
    (w11 : w 11 = 0x937de0#64 ∨ w 11 = 0x937df8#64) (w12 : w 12 = r 10) :
    Leads p lib ⟨759948#64, w, heap⟩
      (Handed H ⟨759948#64, w, heap⟩ [(d, 32), (r 2 - 17248#64, 16384)] fun _ out =>
        Since H [] [(d, 32), (r 2 - 17248#64, 16384)] 4 heap out ∧
          ∃ t : Text, t.at_ = d ∧ t.size + 1 ≤ 57344 ∧
            Texts p H (places r) (c + 4) (t :: ts) m out) := by
  have stack := site.stack
  have number := site.header.object.shown
  have slot := taken_part site.stackTaken (below.trans (by region))
  have taken := taken_part site.stackTaken
    (show Part (r 2 - 17248#64, 16384) (r 2 - 17248#64, 17248) by region)
  have low : r 2 - 864#64 - 16384#64 = r 2 - 17248#64 := by
    rw [BitVec.sub_sub]
    rfl
  have away : Apart (r 2 - 17248#64, 16384) (d, 32) :=
    (show Apart (r 2 - 17248#64, 16384) (r 2 - 864#64, 864) by region).mono_right inside
  have call := leads_format (r := w) (m := heap) cover.format w1 (by rw [w2, low]; region)
    ⟨by rwa [w10], by rw [w10]; exact h.step.owned slot,
      by rw [w2, low]; exact h.step.owned taken, by rwa [w2, w10, low], w11, texts,
      by rw [w12]; region, room⟩
  rw [w2, w10, low] at call
  refine call.mono ?_
  rintro t ⟨back, keeps, step, n, bs, few, string, new⟩
  refine ⟨back, keeps, step, ⟨d, n, bs⟩, rfl, few, h.push step ?_ ?_ string new slot
    fun t mem => (gap t mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inr below, .inr (by region)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun t mem => gap t mem

set_option maxRecDepth 65536 in
/-- The version is too old for the height. -/
theorem leads_rejectVersion (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (frame : Frame p lib cell r u m) (u18 : u 18 = r 11) (u19 : u 19 = r 10)
    (u22 : u 22 = r 2 - 480#64) (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 1326#64, u, m⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Refused p lib H cell r 4#64 m)) := by
  have start : Texts p H (places r) 0 [] m m := .start .refl
  have desk := site.low
  have fresh := site.state
  have texts := site.texts
  have stack := site.stack
  have stateGap := site.stateGap
  obtain ⟨host, ready, u2, u23, kept, _⟩ := id frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have state := desk.state
  have later : Later p m m := .refl
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (print (d := r 2 - 632#64) cover site start texts
    (room.imp fun k all => room_fewer (n := 6) all) (by region) (by region) (by region) (by simp)
    (w11 := .inl (by simp only [↓readPut]))) with q out same keeps ⟨step, z, z1, zs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, by region⟩)
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code'
  have left := (now.step.left (d := 6) room).imp fun k all => room_fewer (n := 2) all
  rv_heap (print (d := r 2 - 480#64) cover site now texts left (by region) (by region) (by region)
    (by simpa [z1] using ⟨by region, by region⟩) (w11 := .inr (by simp only [↓readPut])))
    with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, by region⟩)
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (desk.invalid (cell := cell) (code := 4#64) .block now z1 y1 ⟨zs, ys⟩ fresh host
    ready.text cover.heaps (now.step.left (d := 2) room) (few := by decide))
    with q out same keeps ⟨q10, step, now⟩
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code' 1280
  refine (return_second (cell := cell) cover site ⟨⟨by rv_fact, by rv_fact, by rv_keeps⟩,
    by rv_fact, by rv_fact, host, ready⟩ (by rv_fact) now z1 y1 step.2).frozen keep |>.mono ?_
  rintro ⟨_, w, fin⟩ ⟨⟨rfl, w8, now, host, code, done, short⟩, same⟩
  exact ⟨rfl, refused site frame (later.frozen same) done (by decide) w8 now host code short⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
