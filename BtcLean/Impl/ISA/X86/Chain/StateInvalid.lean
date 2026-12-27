import BtcLean.Impl.ISA.X86.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.StateInvalid.Inline
import BtcLean.Impl.ISA.X86.Chain.StateInvalid.Record

/-!
  # Recording a rejection in Core on x86-64

  `ValidationState::Invalid` stores the result code, copies the two texts into
  the state and sets the mode of the state to invalid. It returns false. The
  binary has one copy of the function for blocks and one for transactions.

  Checked claims:
  * `leads_invalid`: both copies turn a fresh state into a state with the mode
    `1` and the given result code. The strings on the stack still exist.
  * `leads_invalidAmong`: other strings on the stack do not matter.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Invalid
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m0 m1 old m heap : Memory}
  {r u w : Nat → Word} {f g : Flags} {fs sp st a b code : Word} {c : Nat}
  {R qs : List (Word × Nat)} {x y : Text} {ts : List Text} {out : Memory → Prop}

/-- The address after both strings are written. -/
private def close : InvalidCopy → Word
  | .block => 116#64
  | .tx => 111#64

set_option maxRecDepth 65536 in
/-- The mode and the return. -/
private theorem closing {copy : InvalidCopy} (host : Host p lib fs)
    (frame : Frame copy p fs r m0 u heap) (link : Canonical (readLE m0 (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280))
    (top : Shown (reads p) 8 (r 4, 8)) (object : Owned (reads p) (writes p) 8 (r 7, 72))
    (gap : Apart (r 4 - 4280#64, 4288) (r 7, 72)) (mode : readLE heap (r 7) 4 = 0#64)
    (done : ∀ fin, Changes [(r 7, 4)] heap fin → readLE fin (r 7) 4 = 1#64 →
      H.Keeps qs m0 fin ∧ out fin) :
    Leads p lib ⟨base copy + close copy, u, g, heap, fs⟩
      (Handed H ⟨base copy, r, f, m0, fs⟩ qs fun q fin => q 0 = 0#64 ∧ out fin) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, u3, u4, _, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  cases copy
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [base, size, close] at *
    x_run code'
    x_run code'
    x_run code'
    refine leads_pause (known := fun fin => Changes [(r 7, 4)] heap fin ∧
      readLE fin (r 7) 4 = 1#64) ⟨by region, by x_fact; rfl⟩ ?_
    rintro fin ⟨stores, now⟩
    obtain ⟨keeps, ok⟩ := done fin stores now
    exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_side) keeps ⟨by x_fact, ok⟩

set_option maxRecDepth 65536 in
/-- `ValidationState::Invalid` records a rejection and returns false. The call
with the arguments `st`, `code`, `a` and `b` stores the return address below `sp`. Other
strings may exist. -/
theorem leads_invalidAmong (copy : InvalidCopy) (host : Host p lib fs)
    (linked : Linked p CoreBlockAMD64.image m) (heaps : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (w 4) 8)) (df : Forward w) (w4 : w 4 = sp - 8#64)
    (push : Changes [(sp - 8#64, 8)] old m) (desk : Desk (user p) H R sp st a b m1)
    (deep : Deep p H R sp st a b m1) (h : Texts (user p) H R c ts m1 old) (x1 : x.at_ = a)
    (y1 : y.at_ = b) (inX : x ∈ ts) (inY : y ∈ ts)
    (away : ∀ t ∈ ts, Apart (st, 72) (t.at_, 32) ∧ Apart (sp - 4288#64, 4288) (t.at_, 32))
    (small : x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344)
    (fresh : FreshState (user p) H st old) (room : ∃ j, H.room old (j + 2)) (w7 : w 7 = st)
    (w6 : w 6 = code) (w2 : w 2 = a) (w1 : w 1 = b) (few : code.toNat < 2 ^ 32) :
    Leads p lib ⟨base copy, w, f, m, fs⟩
      (Handed H ⟨base copy, w, f, m, fs⟩ [(st, 72), (sp - 4288#64, 4288)] fun q heap =>
        q 0 = 0#64 ∧ Since H [] [(st, 72), (sp - 4288#64, 4288)] 2 old heap ∧
        Settled H R st code (c + 2) ts m1 heap) := by
  subst w7 w6 w2 w1
  obtain rfl : sp = w 4 + 8#64 := by rw [w4, BitVec.sub_add_cancel]
  clear w4
  have finished := fun u v (u1 : u.at_ = w 7 + 8#64) (v1 : v.at_ = w 7 + 40#64)
    (sizes : u.size = x.size ∧ v.size = y.size) mid fin
    (record : Recording (user p) H R (w 7) (w 6) (c + 2) (v :: u :: ts) m1 mid) =>
    settled_among (m := fin) desk.stateTaken desk.stateIn record (fun t mem => (away t mem).1)
      u1 v1 (by rwa [sizes.1, sizes.2])
  obtain ⟨_, _, _, one, oneTaken, _, two, twoTaken, _, state, stateTaken, stateIn, _, _, _, slots,
    stateOne, stateTwo⟩ := desk
  replace one : Owned (reads p) (writes p) 8 (w 2, 32) := one
  replace two : Owned (reads p) (writes p) 8 (w 1, 32) := two
  replace state : Owned (reads p) (writes p) 8 (w 7, 72) := state
  obtain ⟨stack, stackTaken, stackIn, oneGap, twoGap, stateGap⟩ := deep
  obtain ⟨_, _, mode, reason, message⟩ := fresh
  have place : w 4 - 4280#64 = w 4 + 8#64 - 4288#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have eight : Part (w 7 + 8#64, 32) (w 7, 72) := by region
  have forty : Part (w 7 + 40#64, 32) (w 7, 72) := by region
  have before : Since H [] [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)] 0 old m := by
    refine (Since.changes push ?_).parts ?_
    · simpa using taken_part (h.step.owned stackTaken) (by region)
    · simpa using .inr (by region)
  have texts : Texts (user p) H R c ts m1 m := by
    refine h.quiet before ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨stateIn, stackIn⟩
    · simpa using away
  have grow : ∀ {T : List (Word × Nat)} {d e mid fin},
      Since H [] [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)] d m mid → Since H [] T e mid fin →
      (∀ q ∈ T, ∃ r ∈ [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)], Part q r) →
      Since H [] [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)] (d + e) m fin :=
    fun first next inside => first.trans next (by simp) fun q mem => .inl (inside q mem)
  have begun : ∀ mid, Changes [(w 7 + 4#64, 4), (w 4 + 8#64 - 4288#64, 4288)] m mid →
      readLE mid (w 7 + 4#64) 4 = w 6 →
      Since H [] [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)] 0 m mid ∧
      Recording (user p) H R (w 7) (w 6) c ts m1 mid ∧
      readLE mid (w 7 + 8#64) 8 = w 7 + 8#64 + 16#64 ∧
      readLE mid (w 7 + 40#64) 8 = w 7 + 40#64 + 16#64 := by
    intro mid stores result
    have total : Since H [] [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)] 0 m mid := by
      refine (Since.changes stores ?_).parts ?_
      · simpa using ⟨(texts.step.owned stateTaken).field 4 4 (by decide),
          texts.step.owned stackTaken⟩
      · simpa using ⟨.inl (by region), .inr .refl⟩
    refine ⟨total, ⟨by x_fact, result, texts.quiet total ?_ ?_⟩, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨stateIn, stackIn⟩
    · simpa using away
    · x_fact
    · x_fact
  have room0 : ∃ j, H.room m (j + 2) := before.left (by simpa using room)
  have top : Shown (reads p) 8 (w 4, 8) := by
    region
  have deep : Owned (reads p) (writes p) 16 (w 4 - 4280#64, 4280) := by
    rw [place]
    region
  have ne : w 7 + 8#64 ≠ w 2 := fun eq => stateOne.mono eight (w 2)
    (by rw [Hits, eq, BitVec.sub_self]; change 0 < 32; decide)
    (by rw [Hits, BitVec.sub_self]; change 0 < 32; decide)
  have ne' : w 7 + 40#64 ≠ w 1 := fun eq => stateTwo.mono forty (w 1)
    (by rw [Hits, eq, BitVec.sub_self]; change 0 < 32; decide)
    (by rw [Hits, BitVec.sub_self]; change 0 < 32; decide)
  have host' := host
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host'
  have last : ∀ u v u' g mid, Frame copy p fs w m u' mid →
      Since H [] [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)] 2 m mid → u.at_ = w 7 + 8#64 →
      v.at_ = w 7 + 40#64 → u.size = x.size ∧ v.size = y.size →
      Recording (user p) H R (w 7) (w 6) (c + 2) (v :: u :: ts) m1 mid →
      Leads p lib ⟨base copy + close copy, u', g, mid, fs⟩
        (Handed H ⟨base copy, w, f, m, fs⟩ [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)]
          fun q heap => q 0 = 0#64 ∧
            Since H [] [(w 7, 72), (w 4 + 8#64 - 4288#64, 4288)] 2 old heap ∧
            Settled H R (w 7) (w 6) (c + 2) ts m1 heap) := by
    intro u v u' g mid frame since u1 v1 sizes record
    refine closing host frame link deep top state (by rw [place]; exact stateGap) record.mode
      fun fin stores now => ?_
    have all := grow since (Since.changes stores (by
      simpa using (since.owned (texts.step.owned stateTaken)).head 4 (by decide))) (by
      simpa using .inl (.head (by decide)))
    exact ⟨all.keeps,
      (before.trans all (by simp) fun q mem => .inl ⟨q, mem, .refl⟩).less (by simp),
      finished u v u1 v1 sizes mid fin record stores now⟩
  cases copy
  · have code' := linked .blockInvalid
    simp only [base]
    x_run code'
    refine leads_branch (fun yes => absurd yes ne.symm) fun _ => ?_
    refine leads_have (fun mid => Changes [(w 7 + 4#64, 4), (w 4 + 8#64 - 4288#64, 4288)] m mid ∧
      readLE mid (w 7 + 4#64) 4 = w 6) ⟨by region, by x_fact; simpa using low_half few⟩
      fun ⟨stores, result⟩ => ?_
    obtain ⟨since, record, empty, empty'⟩ := begun _ stores result
    have source := record.texts.source (t := x) (a := w 7 + 8#64)
      (s := (w 4 + 8#64 - 4288#64, 4288)) inX (by region)
      (stateTaken.field 8 32 (by decide)) stackTaken (stateGap.mono_right eight) empty
      (x1 ▸ one) (x1 ▸ oneGap) (x1 ▸ stateOne.mono eight)
      small.1 (since.left (room0.imp fun j all => room_fewer (n := 1) (by simpa using all)))
    refine leads_inline (c := .block) (r := w) (m0 := m) (b := w 2) (n := x.size) host deep
      ?_ ?_ ?_ heaps ?_ ?_ ?_ ?_
    · rw [place]
      exact since.owned (texts.step.owned stackTaken)
    · rw [place, ← x1]
      exact source
    · intro u g mid frame step ⟨bs, string, new⟩
      simp only [base, slot, done] at step string frame ⊢
      rw [place] at step
      have wide := step.parts (T := [(w 7 + 8#64, 32), (w 4 + 8#64 - 4288#64, 4288)]) (by
        simpa using ⟨.inl .refl, .inr (.head (by decide))⟩)
      have all := grow since step (by
        simpa using ⟨.inl eight, .inr (.head (by decide))⟩)
      replace record := written record wide string new stateTaken
        (stateTaken.field 8 32 (by decide)) (by region) stateGap
        (stateIn.imp fun r two => ⟨two.1, eight.trans two.2⟩) stackIn
        fun t mem => ⟨(away t mem).1.mono eight, (away t mem).2⟩
      have copy := step.copy ((since.owned (texts.step.owned stateTaken)).field 40 8 (by decide))
        (by simpa using ⟨by region, by region⟩)
      have empty : readLE mid (w 7 + 40#64) 8 = w 7 + 40#64 + 16#64 := by x_fact
      have room := all.left (d := 1) (by simpa using room0)
      obtain ⟨code, u3, u4, u15, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
      simp only [size] at u4
      replace u15 := u15 rfl
      have code' := code .blockInvalid
      have offs : ∀ t ∈ (⟨w 7 + 8#64, x.size, bs⟩ : Text) :: ts,
          Apart (w 7 + 40#64, 32) (t.at_, 32) ∧ Apart (w 4 + 8#64 - 4288#64, 4288) (t.at_, 32) :=
        List.forall_mem_cons.mpr ⟨⟨by dsimp only; region, stateGap.mono_right eight⟩,
          fun t mem => ⟨(away t mem).1.mono forty, (away t mem).2⟩⟩
      have pushed := fun out stores => still (heap := out) record stores stackTaken stateGap stackIn
        fun t mem => (offs t mem).2
      x_run code'
      refine leads_have (fun out => Changes [(w 4 + 8#64 - 4288#64, 4288)] mid out)
        (by region) fun stores => ?_
      have moved := all.trans (Since.changes stores (by
        simpa using all.owned (texts.step.owned stackTaken))) (by simp) (by
        simpa using .inl (.inr .refl))
      have w1' := y1.symm
      x_heap (leads_written (sp := w 4 + 8#64) (x := y) (d := w 7 + 40#64)
        (record := pushed _ stores) (low := by simp only [↓readPut]; region)
        (mem := .tail _ inY) (taken := stateTaken.field 40 32 (by decide))
        (inside := stateIn.imp fun r two => ⟨two.1, forty.trans two.2⟩)
        (empty := by x_fact) (source := y1 ▸ two)
        (small := small.2) (room := moved.left (d := 1) (by simpa using room0)))
        with q out same keeps ⟨step2, v, v1, vs, record⟩
      have total := moved.trans step2 (by simp) (by
        simpa using ⟨.inl (.inl forty), .inl (.inr (by region))⟩)
      have slots := step2.copy (taken_part (moved.owned (texts.step.owned stackTaken))
        (by region : Part (w 4 - 88#64, 96) _)) (by simpa using ⟨by region, by region⟩)
      have fixed := fixed_copy (p := user p) same guardFixed
      refine last ⟨w 7 + 8#64, x.size, bs⟩ v _ _ _ ?_ total rfl v1 ⟨rfl, vs⟩ record
      x_frame
    · x_frame
    all_goals first | exact fun eq => InvalidCopy.noConfusion eq | (intro _; x_fact)
  · have code' := linked .txInvalid
    simp only [base]
    x_run code'
    refine leads_have (fun mid => Changes [(w 7 + 4#64, 4), (w 4 + 8#64 - 4288#64, 4288)] m mid ∧
      readLE mid (w 7 + 4#64) 4 = w 6) ⟨by region, by x_fact; simpa using low_half few⟩
      fun ⟨stores, result⟩ => ?_
    obtain ⟨since, record, empty, empty'⟩ := begun _ stores result
    have x1' := x1.symm
    x_heap (leads_written (sp := w 4 + 8#64) (x := x) (d := w 7 + 8#64) (record := record)
      (low := by simp only [↓readPut]; region) (mem := inX)
      (taken := stateTaken.field 8 32 (by decide))
      (inside := stateIn.imp fun r two => ⟨two.1, eight.trans two.2⟩) (source := x1 ▸ one)
      (offs := fun t mem => ⟨(away t mem).1.mono eight, (away t mem).2⟩)
      (small := small.1) (empty := by x_fact)
      (room := since.left (room0.imp fun j all => room_fewer (n := 1) (by simpa using all))))
      with q out same keeps ⟨step, u, u1, us, record⟩
    have all := grow since step (by simpa using ⟨.inl eight, .inr (by region)⟩)
    have slots := step.copy (taken_part (since.owned (texts.step.owned stackTaken))
      (by region : Part (w 4 - 72#64, 80) _)) (by simpa using ⟨by region, by region⟩)
    have fixed := fixed_copy (p := user p) same guardFixed
    have copy := step.copy ((since.owned (texts.step.owned stateTaken)).field 40 8 (by decide))
      (by simpa using ⟨by region, by region⟩)
    replace empty' : readLE out (w 7 + 40#64) 8 = w 7 + 40#64 + 16#64 := by x_fact
    have code' := linked .txInvalid
    x_run code'
    refine leads_branch (fun yes => absurd yes ne'.symm) fun _ => ?_
    have offs : ∀ t ∈ u :: ts, Apart (w 7 + 40#64, 32) (t.at_, 32) ∧
        Apart (w 4 + 8#64 - 4288#64, 4288) (t.at_, 32) :=
      List.forall_mem_cons.mpr ⟨by rw [u1]; exact ⟨by region, stateGap.mono_right eight⟩,
        fun t mem => ⟨(away t mem).1.mono forty, (away t mem).2⟩⟩
    have source := record.texts.source (t := y) (a := w 7 + 40#64)
      (s := (w 4 + 8#64 - 4288#64, 4288)) (.tail _ inY) (by region)
      (stateTaken.field 40 32 (by decide)) stackTaken (stateGap.mono_right forty) empty'
      (y1 ▸ two) (y1 ▸ twoGap) (y1 ▸ stateTwo.mono forty) small.2
      (all.left (d := 1) (by simpa using room0))
    refine leads_inline (c := .tx) (r := w) (m0 := m) (b := w 1) (n := y.size) host deep
      ?_ ?_ ?_ heaps ?_ ?_ ?_ ?_
    · rw [place]
      exact all.owned (texts.step.owned stackTaken)
    · rw [place, ← y1]
      exact source
    · intro u' g mid frame step2 ⟨bs, string, new⟩
      simp only [base, slot, done] at step2 string ⊢
      rw [place] at step2
      have wide := step2.parts (T := [(w 7 + 40#64, 32), (w 4 + 8#64 - 4288#64, 4288)]) (by
        simpa using ⟨.inl .refl, .inr (.head (by decide))⟩)
      exact last u ⟨w 7 + 40#64, y.size, bs⟩ _ _ _ frame (grow all step2 (by
        simpa using ⟨.inl forty, .inr (.head (by decide))⟩)) u1 rfl ⟨us, rfl⟩
        (written record wide string new stateTaken (stateTaken.field 40 32 (by decide))
          (by region) stateGap (stateIn.imp fun r two => ⟨two.1, forty.trans two.2⟩) stackIn offs)
    · x_frame
    all_goals first | exact fun eq => InvalidCopy.noConfusion eq | (intro _; x_fact)

/-- The same with the two strings of a reject path. -/
theorem leads_invalid (copy : InvalidCopy) (host : Host p lib fs)
    (linked : Linked p CoreBlockAMD64.image m) (heaps : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (w 4) 8)) (df : Forward w) (w4 : w 4 = sp - 8#64)
    (push : Changes [(sp - 8#64, 8)] old m) (desk : Desk (user p) H R sp st a b m1)
    (deep : Deep p H R sp st a b m1) (h : Texts (user p) H R c [y, x] m1 old) (x1 : x.at_ = a)
    (y1 : y.at_ = b) (small : x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344)
    (fresh : FreshState (user p) H st old) (room : ∃ j, H.room old (j + 2)) (w7 : w 7 = st)
    (w6 : w 6 = code) (w2 : w 2 = a) (w1 : w 1 = b) (few : code.toNat < 2 ^ 32) :
    Leads p lib ⟨base copy, w, f, m, fs⟩
      (Handed H ⟨base copy, w, f, m, fs⟩ [(st, 72), (sp - 4288#64, 4288)] fun q heap =>
        q 0 = 0#64 ∧ Since H [] [(st, 72), (sp - 4288#64, 4288)] 2 old heap ∧
        Settled H R st code (c + 2) [y, x] m1 heap) :=
  leads_invalidAmong copy host linked heaps link df w4 push desk deep h x1 y1 (by simp) (by simp)
    (by simpa [x1, y1] using ⟨⟨desk.stateTwo, deep.two⟩, desk.stateOne, deep.one⟩) small fresh room
    w7 w6 w2 w1 few

end BtcLean.Impl.ISA.X86.Chain
