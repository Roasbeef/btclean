import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.StringAssign
import BtcLean.Impl.ISA.X86.Chain.StringDispose
import BtcLean.Impl.ISA.X86.Chain.StringOf

/-!
  # The calls of a reject path in Core on x86-64

  Every rejection builds two strings on the stack, copies them into the state
  and returns their blocks. The bookkeeping is the one of the RV64 proof. The
  stack pointer of the function is `sp`. A call stores the return address
  below it. The theorems speak of the memory `old` before that store.

  Checked claims:
  * `leads_firstText`, `leads_secondText`: the two constructor calls.
  * `leads_copyOne`, `leads_copyTwo`: the calls of `_M_assign` for the two
    strings of the state.
  * `leads_dropText`, `leads_dropBlock`: the return of a string by `_M_dispose`
    and by `operator delete`.
  * `settled`, `Settled.pop`, `Settled.finish`: the state is rejected, and its strings stay short
    while the strings on the stack go back.
  * `reorder`, `reorder_settled`: the order of the strings does not matter.
  * `record_store`: a store into the frame of the caller keeps the record.
  * `drop_copy`: the return of a string keeps the bytes that were in use.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 old m : Memory}
  {w : Nat → Word} {f : Flags} {fs sp st a b d lit code : Word} {n cap c : Nat}
  {R : List (Word × Nat)} {x y t : Text} {ts : List Text}

/-- The strings in another order. -/
theorem reorder {us : List Text} (h : Texts (user p) H R c ts m1 m) (same : ts.Perm us) :
    Texts (user p) H R c us m1 m :=
  ⟨h.step, fun t mem => h.live t (same.mem_iff.mpr mem),
    fun t mem => h.new t (same.mem_iff.mpr mem), fun t mem => h.slot t (same.mem_iff.mpr mem),
    (same.pairwise_iff fun one => ⟨one.1.symm, fun q left s right =>
      (one.2 s right q left).symm⟩).mp h.apart⟩

/-- The state is rejected, both of its strings are short, and the strings on the stack still
exist. -/
def Settled (H : Heap (UserData p)) (R : List (Word × Nat)) (st code : Word) (c : Nat)
    (ts : List Text) (m1 m : Memory) : Prop :=
  Recorded (user p) H R st code c ts m1 m ∧ ShortState st m

/-- The record of a rejection with the strings in another order. -/
theorem reorder_settled {us : List Text} (h : Settled H R st code c ts m1 m)
    (same : ts.Perm us) : Settled H R st code c us m1 m := by
  obtain ⟨⟨mode, result, u, v, u1, v1, texts⟩, short⟩ := h
  exact ⟨⟨mode, result, u, v, u1, v1, reorder texts ((same.cons u).cons v)⟩, short⟩

/-- The mode is set after both strings of the state are written. -/
theorem settled {u v : Text} (desk : Desk (user p) H R sp st a b m1)
    (h : Recording (user p) H R st code c [v, u, y, x] m1 old) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (u1 : u.at_ = st + 8#64) (v1 : v.at_ = st + 40#64)
    (small : u.size + 1 ≤ 57344 ∧ v.size + 1 ≤ 57344) (stores : Changes [(st, 4)] old m)
    (now : readLE m st 4 = 1#64) : Settled H R st code c [y, x] m1 m :=
  ⟨desk.recorded h x1 y1 u1 v1 stores now, h.short u1 v1 small stores⟩

/-- The same with other strings on the stack. -/
theorem settled_among {u v : Text} (taken : H.Owned m1 st 72) (inside : ∃ r ∈ R, Part (st, 72) r)
    (h : Recording (user p) H R st code c (v :: u :: ts) m1 old)
    (away : ∀ t ∈ ts, Apart (st, 72) (t.at_, 32)) (u1 : u.at_ = st + 8#64)
    (v1 : v.at_ = st + 40#64) (small : u.size + 1 ≤ 57344 ∧ v.size + 1 ≤ 57344)
    (stores : Changes [(st, 4)] old m) (now : readLE m st 4 = 1#64) :
    Settled H R st code c ts m1 m := by
  have result := h.result
  have low : Part (st, 4) (st, 72) := by region
  have step : Since H [] [(st, 4)] 0 old m :=
    .changes stores (by simpa using (h.texts.step.owned taken).head 4 (by decide))
  refine ⟨⟨now, by x_fact, u, v, u1, v1, h.texts.quiet step ?_ ?_⟩, h.short u1 v1 small stores⟩
  · obtain ⟨r, mem, part⟩ := inside
    simpa using ⟨r.1, r.2, mem, low.trans part⟩
  · simpa [u1, v1] using ⟨(by region : Apart (st, 4) (st + 40#64, 32)),
      (by region : Apart (st, 4) (st + 8#64, 32)), fun t mem => (away t mem).mono low⟩

/-- A string goes back. -/
theorem Settled.pop {us vs : List Text} (h : Settled H R st code c (us ++ x :: vs) m1 old)
    (desk : Desk (user p) H R sp st a b m1) (step : Since H x.blocks [below sp] 0 old m)
    (gap : ∀ u ∈ us ++ vs, Apart (below sp) (u.at_, 32)) :
    Settled H R st code c (us ++ vs) m1 m :=
  ⟨h.1.pop desk step gap, h.1.short desk step h.2⟩

/-- Both strings are returned. -/
theorem Settled.finish (h : Settled H R st code c [] m1 m) :
    Since H [] R c m1 m ∧ RejectedState (user p) H st code m1 m ∧ ShortState st m :=
  ⟨h.1.finish.1, h.1.finish.2, h.2⟩

/-- The record of a rejection survives a store that hits neither the state nor the
strings. -/
theorem record_store {k : Nat} (h : Settled H R st code c ts m1 old)
    (stores : Changes [(d, k)] old m) (own : H.Owned m1 d k) (inside : ∃ r ∈ R, Part (d, k) r)
    (gap : Apart (d, k) (st, 72)) (gaps : ∀ t ∈ ts, Apart (d, k) (t.at_, 32)) :
    Settled H R st code c ts m1 m := by
  obtain ⟨⟨mode, result, u, v, u1, v1, texts⟩, first, second⟩ := h
  have step : Since H [] [(d, k)] 0 old m :=
    .changes stores (by simpa using texts.step.owned own)
  have one : Apart (d, k) (u.at_, 32) := u1 ▸ gap.mono_right (by region)
  have two : Apart (d, k) (v.at_, 32) := v1 ▸ gap.mono_right (by region)
  have lengths : readLE m (st + 16#64) 8 = readLE old (st + 16#64) 8 ∧
      readLE m (st + 48#64) 8 = readLE old (st + 48#64) 8 := ⟨by x_fact, by x_fact⟩
  exact ⟨⟨by x_fact, by x_fact, u, v, u1, v1, texts.quiet step (by simpa using inside)
    (by simpa using ⟨two, one, gaps⟩)⟩, by rwa [lengths.1], by rwa [lengths.2]⟩

/-- The return of a string keeps bytes that were in use before it was built. -/
theorem drop_copy {k : Nat} (h : Texts (user p) H R c ts m1 old) (mem : x ∈ ts)
    (step : Since H x.blocks [below sp] 0 old m) (own : H.Owned m1 d k)
    (gap : Apart (below sp) (d, k)) : Copy old m d d k := fun _ lt =>
  step.keeps.byte (h.step.owned own) (fun q inside => by
    rcases List.mem_append.mp inside with inside | inside
    · exact ((h.new x mem q inside).apart own).reads
    · exact List.mem_singleton.mp inside ▸ gap.reads) lt

/-- The store of the return address. -/
private theorem pushed (push : Changes [(sp - 8#64, 8)] old m)
    (taken : H.Owned old (sp - 4272#64) 4272) (more : below sp ∈ R) :
    Since H [] R 0 old m := by
  have part : Part (sp - 8#64, 8) (below sp) := by region
  refine (Since.changes push ?_).parts ?_
  · simpa using taken_part taken part
  · simpa using ⟨_, _, more, part⟩

section
variable (host : Host p lib fs) (linked : Linked p CoreBlockAMD64.image m)
  (heaps : lib.Covers (heapLibrary (native H)))
  (link : Canonical (readLE m (w 4) 8)) (df : Forward w) (w4 : w 4 = sp - 8#64)
  (push : Changes [(sp - 8#64, 8)] old m)

include host linked heaps link df w4 push

/-- A call of the constructor for the string at `d`. -/
private theorem build (h : Texts (user p) H R c ts m1 old) (texts : lib.Covers (textLibrary p))
    (stack : Owned (reads p) (writes p) 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (own : Owned (reads p) (writes p) 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (below sp) (d, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (text : TextAt (user p) lit n m) (small : n + 1 ≤ 57344) (room : ∃ j, H.room old (j + 1))
    (w7 : w 7 = d) (w6 : w 6 = lit) :
    Leads p lib ⟨coreAMD64StringOfBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringOfBase, w, f, m, fs⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 old heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = n ∧ Texts (user p) H R (c + 1) (t :: ts) m1 heap) := by
  have before := pushed (R := [below sp]) push (h.step.owned stackTaken) (by simp)
  have h : Texts (user p) H R c ts m1 m := h.quiet before (by simpa using stackIn)
    (by simpa using fun t mem => (off t mem).2)
  have room := before.left (d := 1) (by simpa using room)
  have part : Part (w 4 - 4168#64, 4176) (below sp) := by
    rw [w4]
    region
  have one := units_one small
  refine (leads_stringOf (n := n) host link ?_ ?_ ?_ ?_ ?_ ?_ linked heaps texts df ?_ ?_ ?_).mono
    ?_
  · rw [w4]
    region
  · rw [w4]
    region
  · rw [w7]
    exact own
  · exact taken_part (h.step.owned stackTaken) part
  · rw [w7]
    exact h.step.owned taken
  · rw [w7]
    exact gap.mono part
  · rwa [w6]
  · unfold largeLimit
    omega
  · rwa [one]
  rintro s ⟨back, _, step, bs, string, new⟩
  rw [w7, one] at step
  rw [w7] at string
  have step : Since H [] [(d, 32), below sp] 1 m s.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr (.trans (.head (by decide)) part)⟩)
  refine ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    (fun q mem => .inl ⟨q, mem, .refl⟩), ⟨d, n, bs⟩, rfl, rfl, h.push step ?_ ?_ string new taken
    fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

/-- The constructor of the first string. -/
theorem leads_firstText (desk : Desk (user p) H R sp st a b m1)
    (h : Texts (user p) H R c [] m1 old) (texts : lib.Covers (textLibrary p))
    (text : TextAt (user p) lit n m) (small : n + 1 ≤ 57344) (room : ∃ j, H.room old (j + 1))
    (w7 : w 7 = a) (w6 : w 6 = lit) :
    Leads p lib ⟨coreAMD64StringOfBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringOfBase, w, f, m, fs⟩ [(a, 32), below sp] fun _ heap =>
        Since H [] [(a, 32), below sp] 1 old heap ∧
        ∃ x : Text, x.at_ = a ∧ x.size = n ∧ Texts (user p) H R (c + 1) [x] m1 heap) :=
  build host linked heaps link df w4 push h texts desk.stack desk.stackTaken desk.stackIn desk.one
    desk.oneTaken desk.oneIn desk.oneGap (by simp) text small room w7 w6

/-- The constructor of the second string. -/
theorem leads_secondText (desk : Desk (user p) H R sp st a b m1)
    (h : Texts (user p) H R c [x] m1 old) (x1 : x.at_ = a) (texts : lib.Covers (textLibrary p))
    (text : TextAt (user p) lit n m) (small : n + 1 ≤ 57344) (room : ∃ j, H.room old (j + 1))
    (w7 : w 7 = b) (w6 : w 6 = lit) :
    Leads p lib ⟨coreAMD64StringOfBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringOfBase, w, f, m, fs⟩ [(b, 32), below sp] fun _ heap =>
        Since H [] [(b, 32), below sp] 1 old heap ∧
        ∃ y : Text, y.at_ = b ∧ y.size = n ∧ Texts (user p) H R (c + 1) [y, x] m1 heap) :=
  build host linked heaps link df w4 push h texts desk.stack desk.stackTaken desk.stackIn desk.two
    desk.twoTaken desk.twoIn desk.twoGap (by simpa [x1] using ⟨desk.slots.symm, desk.oneGap⟩)
    text small room w7 w6

/-- A call of `_M_assign` that copies the string `x` to `d` inside the state. -/
private theorem assign (h : Recording (user p) H R st code c ts m1 old) (mem : x ∈ ts)
    (stack : Owned (reads p) (writes p) 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (stateTaken : H.Owned m1 st 72) (stateGap : Apart (below sp) (st, 72))
    (off : Apart (d, 32) (st, 8))
    (own : Owned (reads p) (writes p) 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (below sp) (d, 32))
    (empty : readLE old d 8 = d + 16#64) (source : Owned (reads p) (writes p) 8 (x.at_, 32))
    (offs : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (small : x.size + 1 ≤ 57344) (room : ∃ j, H.room old (j + 1))
    (w7 : w 7 = d) (w6 : w 6 = x.at_) :
    Leads p lib ⟨coreAMD64StringAssignBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringAssignBase, w, f, m, fs⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 old heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = x.size ∧
          Recording (user p) H R st code (c + 1) (t :: ts) m1 heap) := by
  obtain ⟨mode, result, texts⟩ := h
  have before := pushed (R := [below sp]) push (texts.step.owned stackTaken) (by simp)
  have gapState : Apart (sp - 8#64, 8) (st, 72) := stateGap.mono (by region)
  have gapHere : Apart (sp - 8#64, 8) (d, 32) := gap.mono (by region)
  have mode : readLE m st 4 = 0#64 := by x_fact
  have result : readLE m (st + 4#64) 4 = code := by x_fact
  have empty : readLE m d 8 = d + 16#64 := by x_fact
  have texts : Texts (user p) H R c ts m1 m := texts.quiet before (by simpa using stackIn)
    (by simpa using fun t mem => (offs t mem).2)
  have room := before.left (d := 1) (by simpa using room)
  have part : Part (w 4 - 4184#64, 4192) (below sp) := by
    rw [w4]
    region
  refine (leads_assign (n := x.size) host link ?_ ?_ ?_ ?_ linked heaps df).mono ?_
  · rw [w4]
    region
  · rw [w4]
    region
  · exact taken_part (texts.step.owned stackTaken) part
  · rw [w7, w6]
    exact (texts.source mem own taken (s := below sp) stackTaken gap empty source
      (offs x mem).2 (offs x mem).1 small room).part part
  rintro s ⟨back, _, step, bs, string, new⟩
  rw [w7] at step string
  have step : Since H [] [(d, 32), below sp] 1 m s.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr (.trans (.head (by decide)) part)⟩)
  have copy := step.copy ((texts.step.owned stateTaken).head 8 (by decide)) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨off, stateGap.mono_right (.head (by decide))⟩)
  refine ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    (fun q mem => .inl ⟨q, mem, .refl⟩), ⟨d, x.size, bs⟩, rfl, rfl, by x_fact, by x_fact,
    texts.push step ?_ ?_ string new taken fun u mem => (offs u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => offs u mem

/-- One of the two strings is copied to the first string of the state. -/
theorem leads_copyOne (desk : Desk (user p) H R sp st a b m1)
    (h : Recording (user p) H R st code c [y, x] m1 old) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (mem : t ∈ [y, x]) (small : t.size + 1 ≤ 57344)
    (empty : readLE old (st + 8#64) 8 = st + 24#64) (room : ∃ j, H.room old (j + 1))
    (w7 : w 7 = st + 8#64) (w6 : w 6 = t.at_) :
    Leads p lib ⟨coreAMD64StringAssignBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringAssignBase, w, f, m, fs⟩ [(st + 8#64, 32), below sp] fun _ heap =>
        Since H [] [(st + 8#64, 32), below sp] 1 old heap ∧ ∃ u : Text, u.at_ = st + 8#64 ∧
          u.size = t.size ∧ Recording (user p) H R st code (c + 1) [u, y, x] m1 heap) := by
  have part : Part (st + 8#64, 32) (st, 72) := by region
  have object : Owned (reads p) (writes p) 8 (st, 72) := desk.state
  have own : Owned (reads p) (writes p) 8 (t.at_, 32) := by
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact y1 ▸ desk.two
    · exact x1 ▸ desk.one
  refine assign host linked heaps link df w4 push h mem desk.stack desk.stackTaken desk.stackIn
    desk.stateTaken desk.stateGap (by region) (by region) (desk.stateTaken.field 8 32 (by decide))
    (desk.stateIn.imp fun r two => ⟨two.1, part.trans two.2⟩) (desk.stateGap.mono_right part)
    (by rw [empty, BitVec.add_assoc]; rfl) own ?_ small room w7 w6
  simpa [x1, y1] using ⟨⟨desk.stateTwo.mono part, desk.twoGap⟩, desk.stateOne.mono part,
    desk.oneGap⟩

/-- One of the two strings is copied to the second string of the state. -/
theorem leads_copyTwo {u : Text} (desk : Desk (user p) H R sp st a b m1)
    (h : Recording (user p) H R st code c [u, y, x] m1 old) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (u1 : u.at_ = st + 8#64) (mem : t ∈ [y, x]) (small : t.size + 1 ≤ 57344)
    (empty : readLE old (st + 40#64) 8 = st + 56#64) (room : ∃ j, H.room old (j + 1))
    (w7 : w 7 = st + 40#64) (w6 : w 6 = t.at_) :
    Leads p lib ⟨coreAMD64StringAssignBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringAssignBase, w, f, m, fs⟩ [(st + 40#64, 32), below sp]
        fun _ heap => Since H [] [(st + 40#64, 32), below sp] 1 old heap ∧
          ∃ v : Text, v.at_ = st + 40#64 ∧ v.size = t.size ∧
            Recording (user p) H R st code (c + 1) [v, u, y, x] m1 heap) := by
  have part : Part (st + 40#64, 32) (st, 72) := by region
  have other : Part (st + 8#64, 32) (st, 72) := by region
  have object : Owned (reads p) (writes p) 8 (st, 72) := desk.state
  have two : Apart (st + 40#64, 32) (st + 8#64, 32) := by region
  have own : Owned (reads p) (writes p) 8 (t.at_, 32) := by
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact y1 ▸ desk.two
    · exact x1 ▸ desk.one
  refine assign host linked heaps link df w4 push h (.tail _ mem) desk.stack desk.stackTaken
    desk.stackIn desk.stateTaken desk.stateGap (by region) (by region)
    (desk.stateTaken.field 40 32 (by decide))
    (desk.stateIn.imp fun r two => ⟨two.1, part.trans two.2⟩) (desk.stateGap.mono_right part)
    (by rw [empty, BitVec.add_assoc]; rfl) own ?_ small room w7 w6
  simpa [x1, y1, u1] using ⟨⟨two, desk.stateGap.mono_right other⟩, ⟨desk.stateTwo.mono part,
    desk.twoGap⟩, desk.stateOne.mono part, desk.oneGap⟩

/-- The call of `_M_dispose`. -/
theorem leads_dropText (h : Texts (user p) H R c ts m1 old) (mem : x ∈ ts) (x1 : x.at_ = a)
    (stack : Owned (reads p) (writes p) 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272)
    (own : Owned (reads p) (writes p) 8 (a, 32)) (gap : Apart (below sp) (a, 32))
    (w7 : w 7 = a) :
    Leads p lib ⟨coreAMD64StringDisposeBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringDisposeBase, w, f, m, fs⟩ (x.blocks ++ [below sp])
        fun _ heap => Since H x.blocks [below sp] 0 old heap) := by
  subst x1
  have before := pushed (R := [below sp]) push (h.step.owned stackTaken) (by simp)
  have taken := before.owned (h.step.owned stackTaken)
  have text := (h.live x mem).since before (h.step.owned (h.slot x mem)) (by simpa using gap)
  have part : Part (w 4 - 4104#64, 4112) (below sp) := by
    rw [w4]
    region
  have low : Part (w 4 - 4104#64, 4104) (below sp) := .trans (.head (by decide)) part
  refine (leads_dispose (n := x.size) (bs := x.blocks) host linked heaps link df ?_ ?_ ?_ ?_ ?_
    ?_).mono ?_
  · rw [w4]
    region
  · rw [w4]
    region
  · rw [w7]
    exact own.toShown
  · exact taken_part taken low
  · rw [w7]
    exact gap.mono part
  · rw [w7]
    exact text
  · rintro t ⟨back, _, step⟩
    have step := step.parts (T := [below sp]) (by simpa using low)
    exact ⟨back, step.keeps, by simpa using before.before step (by simpa using Part.refl)⟩

end

/-- The call of `operator delete` for the block of a string. -/
theorem leads_dropBlock (heaps : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (w 4) 8)) (df : Forward w) (w4 : w 4 = sp - 8#64)
    (push : Changes [(sp - 8#64, 8)] old m) (stackTaken : H.Owned old (sp - 4272#64) 4272)
    (one : x.blocks = [(d, cap + 1)]) (live : H.block old d (cap + 1)) (small : cap + 1 < 2 ^ 64)
    (stack : Owned (reads p) (writes p) 16 (sp - 4272#64, 4272)) (w7 : w 7 = d)
    (w6 : w 6 = BitVec.ofNat 64 cap + 1#64) :
    Leads p lib ⟨11524928#64, w, f, m, fs⟩ (Handed H ⟨11524928#64, w, f, m, fs⟩
      (x.blocks ++ [below sp]) fun _ heap => Since H x.blocks [below sp] 0 old heap) := by
  have before := pushed (R := [below sp]) push stackTaken (by simp)
  have slot : Part (sp - 8#64, 8) (below sp) := by region
  have live : H.block m d (cap + 1) :=
    (Heap.same push (by simpa using taken_part stackTaken slot)).2.1 ▸ live
  have part : Part (w 4 - 4096#64, 4096) (below sp) := by
    rw [w4]
    region
  refine (leads_delete (n := cap + 1) heaps link df ?_ ?_ ?_ small ?_).mono ?_
  · rw [w4]
    region
  · rw [w4]
    region
  · rw [w6, BitVec.ofNat_add]
  · rwa [w7]
  · rintro t ⟨back, _, release⟩
    rw [w7] at release
    have step : Since H x.blocks [(w 4 - 4096#64, 4096)] 0 m t.mem := by
      rw [one]
      exact .release release
    have step := step.parts (T := [below sp]) (by simpa using part)
    exact ⟨back, step.keeps, by simpa using before.before step (by simpa using Part.refl)⟩

end BtcLean.Impl.ISA.X86.Chain
