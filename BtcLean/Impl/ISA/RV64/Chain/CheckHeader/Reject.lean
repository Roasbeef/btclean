import BtcLean.Impl.ISA.RV64.Chain.CheckHeader.Cover
import BtcLean.Impl.ISA.RV64.Chain.CheckHeader.Frame
import BtcLean.Impl.ISA.RV64.Chain.CheckHeader.Site
import BtcLean.Impl.ISA.RV64.Chain.Reject

/-!
  # The rejection of `CheckBlockHeader` in Core on RV64

  Checked claims:
  * `leads_reject`: the state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {m heap : Memory}
  {r u : Nat → Word}

/-- The ranges that a rejection may change. -/
abbrev places (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - 152#64, 32), (r 2 - 120#64, 32), below (r 2 - 208#64)]

private theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

private theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  rv_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The registers behind the calls of a rejection. -/
abbrev Rest (cell : Word) (r w : Nat → Word) : Prop :=
  w 2 = r 2 - 208#64 ∧ w 8 = 0#64 ∧ w 18 = cell ∧ Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] w r

set_option maxRecDepth 65536 in
/-- The block of the reason goes back. -/
theorem dropReason {x : Text} {c : Nat} {w : Nat → Word} (cover : HeaderCover p lib H)
    (host : Host p lib cell heap) (code : HeaderCode p heap)
    (desk : Desk p H (places r) (r 2 - 208#64) (r 11) (r 2 - 152#64) (r 2 - 120#64) m)
    (now : Recorded p H (places r) (r 11) 4#64 c [x] m heap) (x1 : x.at_ = r 2 - 152#64)
    (short : ShortState (r 11) heap) (rest : Rest cell r w) :
    Leads p lib ⟨coreRV64CheckBlockHeaderBase + 216#64, w, heap⟩
      (Reached (coreRV64CheckBlockHeaderBase + 34#64) fun v out =>
        Rest cell r v ∧ Host p lib cell out ∧ HeaderCode p out ∧
          Recorded p H (places r) (r 11) 4#64 c [] m out ∧ ShortState (r 11) out) := by
  obtain ⟨w2, w8, w18, kept⟩ := rest
  have stack := desk.stack
  have slot := desk.one
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now
  have code' := code.header .checkBlockHeader
  rcases texts.shape (x := x) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [x1] at ptr
    rv_run code' 34
    refine reached ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, host, code,
      now.pop (us := []) (vs := []) desk (by rw [none]; exact .refl) (by simp), short⟩
  · rw [x1] at ptr ne size
    have some : d ≠ r 2 + 18446744073709551480#64 := fun eq => ne (by rw [eq]; bv_omega)
    rv_run code' 34
    rw [ite_eq_right some]
    rv_run code' 34
    rv_heap (leads_delete (n := cap + 1) cover.heaps (size := by
      simp only [↓readPut]
      rw [BitVec.ofNat_add])) with q out same keeps _
    rename_i gone
    have step : Since H x.blocks [below (r 2 - 208#64)] 0 heap out := by
      rw [one]
      refine (Since.release gone).parts ?_
      simp only [List.mem_singleton, exists_eq_left, forall_eq]
      region
    have code' := code.header .checkBlockHeader
    rv_run code' 34
    refine reached ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, host, code,
      now.pop (us := []) (vs := []) desk step (by simp),
      now.short (us := []) (vs := []) desk step short⟩

set_option maxRecDepth 65536 in
/-- The block of the message goes back. -/
theorem dropMessage {x y : Text} {c : Nat} {w : Nat → Word} (cover : HeaderCover p lib H)
    (host : Host p lib cell heap) (code : HeaderCode p heap)
    (desk : Desk p H (places r) (r 2 - 208#64) (r 11) (r 2 - 152#64) (r 2 - 120#64) m)
    (now : Recorded p H (places r) (r 11) 4#64 c [y, x] m heap) (x1 : x.at_ = r 2 - 152#64)
    (y1 : y.at_ = r 2 - 120#64) (short : ShortState (r 11) heap) (rest : Rest cell r w) :
    Leads p lib ⟨coreRV64CheckBlockHeaderBase + 196#64, w, heap⟩
      (Reached (coreRV64CheckBlockHeaderBase + 34#64) fun v out =>
        Rest cell r v ∧ Host p lib cell out ∧ HeaderCode p out ∧
          Recorded p H (places r) (r 11) 4#64 c [] m out ∧ ShortState (r 11) out) := by
  obtain ⟨w2, w8, w18, kept⟩ := rest
  have stack := desk.stack
  have slot := desk.two
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now
  have off : ∀ u ∈ [] ++ [x], Apart (below (r 2 - 208#64)) (u.at_, 32) := by
    simpa [x1] using desk.oneGap
  have code' := code.header .checkBlockHeader
  rcases texts.shape (x := y) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [y1] at ptr
    rv_run code' 216
    exact dropReason cover host code desk (now.pop (us := []) (vs := [x]) desk
      (by rw [none]; exact .refl) off) x1 short ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  · rw [y1] at ptr ne size
    have some : d ≠ r 2 + 18446744073709551512#64 := fun eq => ne (by rw [eq]; bv_omega)
    rv_run code' 216
    rw [ite_eq_right some]
    rv_run code' 216
    rv_heap (leads_delete (n := cap + 1) cover.heaps (size := by
      simp only [↓readPut]
      rw [BitVec.ofNat_add])) with q out same keeps _
    rename_i gone
    have step : Since H y.blocks [below (r 2 - 208#64)] 0 heap out := by
      rw [one]
      refine (Since.release gone).parts ?_
      simp only [List.mem_singleton, exists_eq_left, forall_eq]
      region
    exact dropReason cover host code desk (now.pop (us := []) (vs := [x]) desk step off) x1
      (now.short (us := []) (vs := [x]) desk step short)
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The rejection. -/
theorem leads_reject (cover : HeaderCover p lib H) (frame : Frame p lib cell r u m)
    (u8 : u 8 = 0#64) (u9 : u 9 = r 11)
    (desk : Desk p H (places r) (r 2 - 208#64) (r 11) (r 2 - 152#64) (r 2 - 120#64) m)
    (fresh : FreshState p H (r 11) m)
    (texts : Constant p coreRV64HeaderTextsBase coreRV64HeaderTexts m)
    (room : ∃ k, H.room m (k + 4)) (slots : H.Owned m (r 2 - 56#64) 56)
    (gap : Apart (r 11, 72) (r 2 - 56#64, 56)) :
    Leads p lib ⟨coreRV64CheckBlockHeaderBase + 116#64, u, m⟩
      (Reached (coreRV64CheckBlockHeaderBase + 34#64) fun v heap =>
        Frame p lib cell r v heap ∧ v 8 = 0#64 ∧ Since H [] (places r) 4 m heap ∧
          RejectedState p H (r 11) 4#64 m heap ∧ ShortState (r 11) heap) := by
  have start : Texts p H (places r) 0 [] m m := .start .refl
  obtain ⟨host, code, u2, u18, kept, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have one := texts.text 0 9 (by decide) (b := 0x936d10#64) rfl (by decide) (by decide)
  have two := texts.text 16 20 (by decide) (b := 0x936d20#64) rfl (by decide) (by decide)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have state := desk.state
  have later : Later p m m := .refl
  have code' := code.header .checkBlockHeader
  rv_run code'
  rv_heap (desk.reason (cell := cell) start host code.text cover.heaps cover.texts one (by decide)
      (start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  have code' := code.header .checkBlockHeader
  rv_run code'
  rv_heap (desk.message (cell := cell) now x1 host code.text cover.heaps cover.texts
    two (by decide) (now.room room 1 (by decide)))
    with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
  have code' := code.header .checkBlockHeader
  rv_run code'
  obtain ⟨now, reason, message⟩ :=
    desk.stored now x1 y1 fresh (stores (r 11 + 4#64)) (stored _ (v := 4#64) (by decide))
  have before := fresh.message
  have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
  rv_heap (desk.reasonCopied (cell := cell) now x1 y1 (by omega) reason host code.text cover.heaps
    (now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
  have kept := step.copy taken (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
  have message : readLE out (r 11 + 40#64) 8 = r 11 + 56#64 := by rv_fact
  have code' := code.header .checkBlockHeader
  rv_run code'
  rv_heap (desk.messageCopied (cell := cell) now x1 y1 u1 (by omega) message host code.text
    cover.heaps (now.texts.room room 1 (by decide))) with q out same keeps ⟨step, v, v1, vs, now⟩
  have mode := now.mode
  have code' := code.header .checkBlockHeader
  rv_run code' 196
  rv_run code' 196
  have short := now.short u1 v1 (by omega) (stores (r 11) (v := 1#64))
  have now := desk.recorded now x1 y1 u1 v1 (stores (r 11)) (stored _ (v := 1#64) (by decide))
  refine (dropMessage (r := r) (cell := cell) (m := m) cover host code desk now x1 y1
    short ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩).frozen keep |>.mono ?_
  rintro ⟨_, w, fin⟩ ⟨⟨rfl, ⟨w2, w8, w18, kept⟩, host, code, done, short⟩, same⟩
  obtain ⟨since, rejected⟩ := done.finish
  dsimp only at since same w2 w18 kept
  have slots := since.copy slots (by
    simpa using ⟨gap, by region, by region, by region⟩)
  have cells := fixed_copy (a := cell) (n := 8) (later.frozen same) guardFixed
  refine ⟨rfl, ?_, w8, since, rejected, short⟩
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain.CheckHeader
