import BtcLean.Impl.ISA.X86.Chain.ContextHeader.RejectEnd

/-!
  # The rejection of an old version in Core on x86-64

  This rejection prints the version into both strings.

  Checked claims:
  * `leads_rejectVersion`: the state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Reached reached
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a code : Word} {x last : BlockHeader} {rest : Branch} {m0 m old heap : Memory}
  {r u w : Nat → Word} {f g : Flags} {shows : Nat → Prop} {y z : Text} {c : Nat}

/-- A call that prints the version into the string at `d`. The call stored the return
address into the memory `old`. -/
private theorem print {d : Word} {ts : List Text} (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (h : Texts (user p) H (places r) c ts m old)
    (texts : Literals p coreAMD64ContextTextsBase coreAMD64ContextTexts heap)
    (reasons : Literals p coreAMD64ContextReasonsBase coreAMD64ContextReasons heap)
    (push : Changes [(r 4 - 816#64, 8)] old heap)
    (room : ∃ k, H.room old (k + 4)) (own : Owned (reads p) (writes p) 8 (d, 32))
    (inside : Part (d, 32) (r 4 - 808#64, 744))
    (gap : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (r 4 - 17208#64, 16400) (t.at_, 32))
    (link : Canonical (readLE heap (w 4) 8)) (df : Forward w) (w4 : w 4 = r 4 - 816#64)
    (w7 : w 7 = d) (w6 : w 6 = 0xc12d78#64 ∨ w 6 = 0xc16c0a#64) (w2 : w 2 = r 7) :
    Leads p lib ⟨1655296#64, w, f, heap, fs⟩
      (Handed H ⟨1655296#64, w, f, heap, fs⟩ [(d, 32), (r 4 - 17208#64, 16400)] fun _ out =>
        Since H [] [(d, 32), (r 4 - 17208#64, 16400)] 4 old out ∧
          ∃ t : Text, t.at_ = d ∧ t.size + 1 ≤ 57344 ∧
            Texts (user p) H (places r) (c + 4) (t :: ts) m out) := by
  have stack := site.stack
  have number := site.header.object.user.1
  have below : Part (d, 32) (r 4 - 17208#64, 17144) := inside.trans (by region)
  have slot := taken_part site.stackTaken (below.trans (.head (by decide)))
  have taken := taken_part site.stackTaken
    (show Part (r 4 - 17208#64, 16400) (r 4 - 17208#64, 17216) by region)
  have before : Since H [] [(r 4 - 17208#64, 16400)] 0 old heap :=
    (Since.changes push (by
      simpa using h.step.owned (taken_part site.stackTaken (by region)))).parts (by
        simpa using (by region : Part (r 4 - 816#64, 8) (r 4 - 17208#64, 16400)))
  have h := h.quiet before (by simpa using .inr (by region)) (by simpa using fun t mem =>
    (gap t mem).2)
  have low : r 4 - 816#64 - 16384#64 = r 4 - 17200#64 := by
    rw [BitVec.sub_sub]
    rfl
  have part : Part (r 4 - 17200#64, 16384) (r 4 - 17208#64, 16400) := by region
  have away : Apart (r 4 - 17208#64, 16400) (d, 32) :=
    (show Apart (r 4 - 17208#64, 16400) (r 4 - 808#64, 744) by region).mono_right inside
  have call := leads_format (r := w) (m := heap) (f := f) (fs := fs) cover.format link df
    (by rw [w4]; region) (by rw [w4]; region)
    ⟨by rwa [w7], by rw [w7]; exact h.step.owned slot,
      by rw [w4, low]; exact taken_part (h.step.owned taken) part,
      by rw [w4, w7, low]; exact away.mono part, w6, texts, reasons, by rw [w2]; region,
      before.left (d := 4) (by simpa using room)⟩
  rw [w4, w7, low] at call
  refine call.mono ?_
  rintro t ⟨back, keeps, step, n, bs, few, string, new⟩
  have step : Since H [] [(d, 32), (r 4 - 17208#64, 16400)] 4 heap t.mem :=
    step.parts (by simpa using ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    fun q mem => .inl ⟨q, mem, .refl⟩, ⟨d, n, bs⟩, rfl, few,
    h.push step ?_ ?_ string new slot fun t mem => (gap t mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inr below, .inr (by region)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun t mem => gap t mem

set_option maxRecDepth 65536 in
/-- The version is too old for the height. -/
theorem leads_rejectVersion (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (frame : Frame p fs r m0 u m) (u3 : u 3 = r 6)
    (u15 : u 15 = r 7) (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 1840#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs
        (Refused p fs H r m0 4#64 m)) := by
  have start : Texts (user p) H (places r) 0 [] m m := .start .refl
  have desk := site.low
  have turned := site.turned
  have deep := site.deep
  have fresh := site.state
  have stateGap := site.stateGap
  obtain ⟨linked, u4, u5, df, _, _, _, _, _, _, _, _⟩ := id frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have texts := site.texts
  have reasons := site.reasons
  have later : Frozen (user p) m m := .refl
  simp only [subLiteral] at desk turned deep
  have text := linked.text
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_heap (print (d := r 4 + 18446744073709551176#64) cover site start texts reasons
    (push := by region) (room := room.imp fun k all => room_fewer (n := 6) all)
    (own := by region) (inside := by region) (gap := by simp) (w4 := by x_fact)
    (w6 := .inl (by x_fact))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, by region⟩)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  have left := (now.step.left (d := 6) room).imp fun k all => room_fewer (n := 2) all
  x_heap (print (d := r 4 + 18446744073709551016#64) cover site now texts reasons
    (push := by region) (room := left) (own := by region) (inside := by region)
    (gap := by simpa [x1] using ⟨by region, by region⟩) (w4 := by x_fact)
    (w6 := .inr (by x_fact))) with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, by region⟩)
  have now := reorder now (us := [x, y]) (.swap ..)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_heap (leads_invalid (code := 4#64) .block host text cover.heaps (w4 := by x_fact)
    (push := slot) (desk := turned) (deep := deep) (h := now) (x1 := y1) (y1 := x1)
    (small := ⟨ys, xs⟩) (fresh := fresh) (room := now.step.left (d := 2) room)
    (few := by decide)) with q out same keeps ⟨q0, step, now⟩
  have now := reorder_recorded now (us := [y, x]) (.swap ..)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code' 850
  refine (return_called host cover site linked ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
    (by x_fact) (by x_fact) now (by simpa only [subLiteral] using y1)
    (by simpa only [subLiteral] using x1)).frozen keep |>.mono ?_
  rintro ⟨_, w, _, fin, _⟩ ⟨⟨rfl, rfl, w0, rest, done⟩, same⟩
  exact ⟨rfl, rfl, refused host site frame (later.frozen same) done (by decide) w0 rest⟩

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
