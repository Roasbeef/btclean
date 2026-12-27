import BtcLean.Impl.ISA.RV64.Chain.StringDispose
import BtcLean.Impl.ISA.RV64.Chain.StringOf
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The calls of a reject path in Core on RV64

  Every rejection builds a reason and a message on the stack, records them with
  a result code in the state, and returns the blocks of the two strings. The
  theorems treat the calls in this order. They speak of the addresses only, so
  they serve every function.

  Checked claims:
  * `Desk.reason`, `Desk.message`: the two constructor calls.
  * `Desk.invalid`: the call of `ValidationState::Invalid`.
  * `Desk.dropMessage`, `Desk.dropReason`: the two returns. Afterwards only the
    state and the stack have changed, and the state is rejected.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m heap : Memory}
  {w : Nat → Word} {cell sp st a b lit code : Word} {n k c : Nat} {R : List (Word × Nat)}
  {x y : Text} {ts : List Text}

/-- The places that a reject path uses. The stack pointer is `sp`, the state is at
`st`, and the strings are at `a` and `b`. All of them lie in the ranges `R`, which
the caller expects to change. -/
structure Desk (p : Permissions) (H : Heap (Data p)) (R : List (Word × Nat)) (sp st a b : Word)
    (m1 : Memory) : Prop where
  /-- The stack for the called functions. -/
  stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272)
  /-- It is in use. -/
  stackTaken : H.Owned m1 (sp - 4272#64) 4272
  /-- It may change. -/
  stackIn : ∃ r ∈ R, Part (sp - 4272#64, 4272) r
  /-- The reason. -/
  one : Owned p.readable p.writable 8 (a, 32)
  /-- It is in use. -/
  oneTaken : H.Owned m1 a 32
  /-- It may change. -/
  oneIn : ∃ r ∈ R, Part (a, 32) r
  /-- The message. -/
  two : Owned p.readable p.writable 8 (b, 32)
  /-- It is in use. -/
  twoTaken : H.Owned m1 b 32
  /-- It may change. -/
  twoIn : ∃ r ∈ R, Part (b, 32) r
  /-- The state. -/
  state : Owned p.readable p.writable 8 (st, 72)
  /-- It is in use. -/
  stateTaken : H.Owned m1 st 72
  /-- It may change. -/
  stateIn : ∃ r ∈ R, Part (st, 72) r
  /-- The reason is not on the stack of the called functions. -/
  oneGap : Apart (sp - 4272#64, 4272) (a, 32)
  /-- Neither is the message. -/
  twoGap : Apart (sp - 4272#64, 4272) (b, 32)
  /-- Neither is the state. -/
  stateGap : Apart (sp - 4272#64, 4272) (st, 72)
  /-- The strings are apart. -/
  slots : Apart (a, 32) (b, 32)
  /-- The reason is apart from the state. -/
  stateOne : Apart (st, 72) (a, 32)
  /-- The message is apart from the state. -/
  stateTwo : Apart (st, 72) (b, 32)

/-- The places are still in use after other steps. -/
theorem Desk.since {S : List (Word × Nat)} (h : Desk p H R sp st a b m1)
    (step : Since H [] S c m1 m) : Desk p H R sp st a b m :=
  { h with
    stackTaken := step.owned h.stackTaken
    oneTaken := step.owned h.oneTaken
    twoTaken := step.owned h.twoTaken
    stateTaken := step.owned h.stateTaken }

/-- The stack for the called functions. -/
abbrev below (sp : Word) : Word × Nat := (sp - 4272#64, 4272)

/-- A call of the constructor for the string at `d`. -/
private theorem build {d : Word} (h : Texts p H R c ts m1 m) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (heaps : lib.Covers (heapLibrary H))
    (texts : lib.Covers (textLibrary p))
    (stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (below sp) (d, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (text : TextAt p lit n m) (small : n + 1 ≤ 57344) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = d) (w11 : w 11 = lit) :
    Leads p lib ⟨coreRV64StringOfBase, w, m⟩
      (Handed H ⟨coreRV64StringOfBase, w, m⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = n ∧ Texts p H R (c + 1) (t :: ts) m1 heap) := by
  have part : Part (sp - 4160#64, 4160) (below sp) := by region
  have inner : H.Owned m (sp - 4160#64) 4160 :=
    taken_part (h.step.owned stackTaken) part
  have one := units_one small
  have site : TextSite p H n w m := by
    refine ⟨w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [w2, w10, w11]
    · region
    · exact own
    · exact inner
    · exact h.step.owned taken
    · exact gap.mono part
    · exact text
    · unfold largeLimit
      omega
    · rwa [one]
  refine (leads_stringOf host code heaps texts site).mono ?_
  rintro t ⟨back, _, step, bs, string, new⟩
  rw [w2, w10, one] at step
  rw [w10] at string
  have step : Since H [] [(d, 32), below sp] 1 m t.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, step, ⟨d, n, bs⟩, rfl, rfl, h.push step ?_ ?_ string new taken
    fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

/-- The constructor of the reason. -/
theorem Desk.reason (desk : Desk p H R sp st a b m1) (h : Texts p H R c [] m1 m)
    (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (texts : lib.Covers (textLibrary p))
    (text : TextAt p lit n m) (small : n + 1 ≤ 57344) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = a) (w11 : w 11 = lit) :
    Leads p lib ⟨coreRV64StringOfBase, w, m⟩
      (Handed H ⟨coreRV64StringOfBase, w, m⟩ [(a, 32), below sp] fun _ heap =>
        Since H [] [(a, 32), below sp] 1 m heap ∧
        ∃ x : Text, x.at_ = a ∧ x.size = n ∧ Texts p H R (c + 1) [x] m1 heap) :=
  build h host code heaps texts desk.stack desk.stackTaken desk.stackIn desk.one desk.oneTaken
    desk.oneIn desk.oneGap (by simp) text small room w1 w2 w10 w11

/-- The constructor of the message. -/
theorem Desk.message (desk : Desk p H R sp st a b m1) (h : Texts p H R c [x] m1 m)
    (x1 : x.at_ = a) (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (texts : lib.Covers (textLibrary p))
    (text : TextAt p lit n m) (small : n + 1 ≤ 57344) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = b) (w11 : w 11 = lit) :
    Leads p lib ⟨coreRV64StringOfBase, w, m⟩
      (Handed H ⟨coreRV64StringOfBase, w, m⟩ [(b, 32), below sp] fun _ heap =>
        Since H [] [(b, 32), below sp] 1 m heap ∧
        ∃ y : Text, y.at_ = b ∧ y.size = n ∧ Texts p H R (c + 1) [y, x] m1 heap) :=
  build h host code heaps texts desk.stack desk.stackTaken desk.stackIn desk.two desk.twoTaken
    desk.twoIn desk.twoGap (by simpa [x1] using ⟨desk.slots.symm, desk.oneGap⟩) text small room w1
    w2 w10 w11

/-- The state is rejected and the strings on the stack still exist. -/
structure Recorded (p : Permissions) (H : Heap (Data p)) (R : List (Word × Nat)) (st code : Word)
    (c : Nat) (ts : List Text) (m1 m : Memory) : Prop where
  /-- The mode is invalid. -/
  mode : readLE m st 4 = 1#64
  /-- The result code. -/
  result : readLE m (st + 4#64) 4 = code
  /-- The strings of the state come first. -/
  texts : ∃ u v : Text, u.at_ = st + 8#64 ∧ v.at_ = st + 40#64 ∧ Texts p H R c (v :: u :: ts) m1 m

/-- The call of `ValidationState::Invalid`. Other strings may exist. -/
theorem Desk.invalidAmong (copy : InvalidCopy) (desk : Desk p H R sp st a b m1)
    (h : Texts p H R c ts m1 m) (x1 : x.at_ = a) (y1 : y.at_ = b) (inX : x ∈ ts) (inY : y ∈ ts)
    (away : ∀ t ∈ ts, Apart (st, 72) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (small : x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344) (fresh : FreshState p H st m)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (room : ∃ j, H.room m (j + 2))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = st) (w11 : w 11 = code)
    (w12 : w 12 = a) (w13 : w 13 = b) (few : code.toNat < 2 ^ 32) :
    Leads p lib ⟨copy.base, w, m⟩ (Handed H ⟨copy.base, w, m⟩ [(st, 72), below sp] fun q heap =>
      q 10 = 0#64 ∧ (Since H [] [(st, 72), below sp] 2 m heap ∧ ShortState st heap) ∧
      Recorded p H R st code (c + 2) ts m1 heap) := by
  obtain ⟨object, taken, mode, reason, message⟩ := fresh
  have room' : ∃ j, H.room m (j + 1) := room.elim fun j all => ⟨j + 1, all⟩
  have eight : Part (st + 8#64, 32) (st, 72) := by region
  have forty : Part (st + 40#64, 32) (st, 72) := by region
  have one : Source p H (st + 8#64) a (below sp) x.size m := by
    have := h.source (t := x) (a := st + 8#64) (s := below sp) inX (by region)
      (desk.stateTaken.field 8 32 (by decide)) desk.stackTaken (desk.stateGap.mono_right eight)
      (by rw [reason, BitVec.add_assoc]; rfl) (x1 ▸ desk.one) (x1 ▸ desk.oneGap)
      (x1 ▸ desk.stateOne.mono eight) small.1 room'
    rwa [x1] at this
  have two : Source p H (st + 40#64) b (below sp) y.size m := by
    have := h.source (t := y) (a := st + 40#64) (s := below sp) inY (by region)
      (desk.stateTaken.field 40 32 (by decide)) desk.stackTaken (desk.stateGap.mono_right forty)
      (by rw [message, BitVec.add_assoc]; rfl) (y1 ▸ desk.two) (y1 ▸ desk.twoGap)
      (y1 ▸ desk.stateTwo.mono forty) small.2 room'
    rwa [y1] at this
  have site : InvalidSite p H x.size y.size w m := by
    refine ⟨w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, room⟩ <;> simp only [w2, w10, w12, w13]
    · exact desk.stack
    · exact h.step.owned desk.stackTaken
    · exact ⟨object, taken, mode, reason, message⟩
    · exact desk.stateGap
    · exact one
    · exact two
    · exact desk.stateOne
    · exact desk.stateTwo
  refine (leads_invalid copy host linked heaps site (w11 ▸ few)).mono ?_
  rintro t ⟨back, _, q10, ⟨step, short⟩, rejected⟩
  rw [w2, w10] at step
  rw [w10] at short
  rw [w10, w11] at rejected
  obtain ⟨u, v, u1, v1, texts⟩ := h.record step
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨desk.stateIn, desk.stackIn⟩)
    (fun t mem => by simpa using away t mem) rejected desk.stateTaken fun t mem => (away t mem).1
  exact ⟨back, step.keeps, q10, ⟨step, short⟩, rejected.mode, rejected.result, u, v, u1, v1, texts⟩

/-- The call of `ValidationState::Invalid` with the two strings of a reject path. -/
theorem Desk.invalid (copy : InvalidCopy) (desk : Desk p H R sp st a b m1)
    (h : Texts p H R c [y, x] m1 m) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (small : x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344) (fresh : FreshState p H st m)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (room : ∃ j, H.room m (j + 2))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = st) (w11 : w 11 = code)
    (w12 : w 12 = a) (w13 : w 13 = b) (few : code.toNat < 2 ^ 32) :
    Leads p lib ⟨copy.base, w, m⟩ (Handed H ⟨copy.base, w, m⟩ [(st, 72), below sp] fun q heap =>
      q 10 = 0#64 ∧ (Since H [] [(st, 72), below sp] 2 m heap ∧ ShortState st heap) ∧
      Recorded p H R st code (c + 2) [y, x] m1 heap) :=
  desk.invalidAmong copy h x1 y1 (by simp) (by simp)
    (by simpa [x1, y1] using ⟨⟨desk.stateTwo, desk.twoGap⟩, desk.stateOne, desk.oneGap⟩) small
    fresh host linked heaps room w1 w2 w10 w11 w12 w13 few

/-- A step that returns the block of a string on the stack. -/
theorem Recorded.pop {us vs : List Text} (desk : Desk p H R sp st a b m1)
    (h : Recorded p H R st code c (us ++ x :: vs) m1 m)
    (step : Since H x.blocks [below sp] 0 m heap)
    (gap : ∀ u ∈ us ++ vs, Apart (below sp) (u.at_, 32)) :
    Recorded p H R st code c (us ++ vs) m1 heap := by
  obtain ⟨mode, result, u, v, u1, v1, texts⟩ := h
  have taken := texts.step.owned desk.stateTaken
  have copy : Copy m heap st st 72 := fun _ lt => step.keeps.byte taken (fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ((texts.new x (by simp) q mem).apart desk.stateTaken).reads
    · rw [List.mem_singleton] at mem
      exact mem ▸ desk.stateGap.reads) lt
  refine ⟨by rv_fact, by rv_fact, u, v, u1, v1, ?_⟩
  have := texts.pop (us := v :: u :: us) (vs := vs) step (by simpa using desk.stackIn) (by
    have one : Apart (below sp) (st + 8#64, 32) := desk.stateGap.mono_right (by region)
    have two : Apart (below sp) (st + 40#64, 32) := desk.stateGap.mono_right (by region)
    intro t mem
    simp only [List.cons_append, List.mem_cons] at mem
    simp only [List.mem_singleton, forall_eq]
    rcases mem with rfl | rfl | mem
    · rwa [v1]
    · rwa [u1]
    · exact gap t mem)
  exact this

/-- The strings of the state are still short afterwards. -/
theorem Recorded.short {us vs : List Text} (desk : Desk p H R sp st a b m1)
    (h : Recorded p H R st code c (us ++ x :: vs) m1 m)
    (step : Since H x.blocks [below sp] 0 m heap) (short : ShortState st m) :
    ShortState st heap := by
  obtain ⟨_, _, u, v, _, _, texts⟩ := h
  obtain ⟨one, two⟩ := short
  have copy : Copy m heap st st 72 := fun _ lt =>
    step.keeps.byte (texts.step.owned desk.stateTaken) (fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact ((texts.new x (by simp) q mem).apart desk.stateTaken).reads
      · rw [List.mem_singleton] at mem
        exact mem ▸ desk.stateGap.reads) lt
  unfold ShortState
  rw [show readLE heap (st + 16#64) 8 = readLE m (st + 16#64) 8 by rv_fact,
    show readLE heap (st + 48#64) 8 = readLE m (st + 48#64) 8 by rv_fact]
  exact ⟨one, two⟩

/-- The call of `_M_dispose`. -/
theorem Texts.dispose (h : Texts p H R c ts m1 m) (mem : x ∈ ts) (x1 : x.at_ = a)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272)
    (own : Owned p.readable p.writable 8 (a, 32)) (gap : Apart (below sp) (a, 32))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = a) :
    Leads p lib ⟨coreRV64StringDisposeBase, w, m⟩
      (Handed H ⟨coreRV64StringDisposeBase, w, m⟩ (x.blocks ++ [below sp]) fun _ heap =>
        Since H x.blocks [below sp] 0 m heap) := by
  subst x1
  have part : Part (sp - 4128#64, 4128) (below sp) := by region
  have inner := taken_part (h.step.owned stackTaken) part
  refine (leads_dispose (n := x.size) (bs := x.blocks) host linked heaps w1 ?_ ?_ ?_ ?_ ?_).mono ?_
  · rw [w2]
    region
  · rw [w10]
    exact own.toShown
  · rwa [w2]
  · rw [w2, w10]
    exact gap.mono part
  · rw [w10]
    exact h.live x mem
  · rintro t ⟨back, _, step⟩
    rw [w2] at step
    have step := step.parts (T := [below sp]) (by simpa using part)
    exact ⟨back, step.keeps, step⟩

/-- The call of `operator delete` for the block of a string. -/
theorem Texts.delete {d : Word} {cap : Nat}
    (one : x.blocks = [(d, cap + 1)]) (live : H.block m d (cap + 1)) (small : cap + 1 < 2 ^ 64)
    (heaps : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = d)
    (w11 : w 11 = BitVec.ofNat 64 cap + 1#64) :
    Leads p lib ⟨8745470#64, w, m⟩ (Handed H ⟨8745470#64, w, m⟩ (x.blocks ++ [below sp])
      fun _ heap => Since H x.blocks [below sp] 0 m heap) := by
  have part : Part (sp - 4096#64, 4096) (below sp) := by region
  refine (leads_delete (n := cap + 1) heaps w1 ?_ ?_ small ?_).mono ?_
  · rw [w2]
    region
  · rw [w11, BitVec.ofNat_add]
  · rwa [w10]
  · rintro t ⟨back, _, release⟩
    rw [w2, w10] at release
    have step : Since H x.blocks [(sp - 4096#64, 4096)] 0 m t.mem := by
      rw [one]
      exact .release release
    have step := step.parts (T := [below sp]) (by simpa using part)
    exact ⟨back, step.keeps, step⟩

/-- A string without a block needs no return. -/
theorem Texts.nothing (none : x.blocks = []) (m : Memory) : Since H x.blocks R 0 m m := by
  rw [none]
  exact .refl

/-- The two forms of a string for code that returns the block itself. -/
theorem Texts.shape (h : Texts p H R c ts m1 m) (mem : x ∈ ts) :
    (x.blocks = [] ∧ readLE m x.at_ 8 = x.at_ + 16#64) ∨ ∃ d cap, x.blocks = [(d, cap + 1)] ∧
      readLE m x.at_ 8 = d ∧ d ≠ x.at_ + 16#64 ∧
      readLE m (x.at_ + 16#64) 8 = BitVec.ofNat 64 cap ∧ cap + 1 < 2 ^ 64 ∧
      H.block m d (cap + 1) := by
  obtain ⟨_, d, ptr, ⟨none, _, at_⟩ | ⟨cap, one, _, small, room, _, _, live, off⟩⟩ := h.live x mem
  · exact .inl ⟨none, ptr.trans at_⟩
  · unfold largeLimit at small
    exact .inr ⟨d, cap, one, ptr, heap_outside off, room, by omega, live⟩

/-- The two forms of a string for code that returns the block itself. -/
theorem Recorded.shape (h : Recorded p H R st code c ts m1 m) (mem : x ∈ ts) :
    (x.blocks = [] ∧ readLE m x.at_ 8 = x.at_ + 16#64) ∨ ∃ d cap, x.blocks = [(d, cap + 1)] ∧
      readLE m x.at_ 8 = d ∧ d ≠ x.at_ + 16#64 ∧
      readLE m (x.at_ + 16#64) 8 = BitVec.ofNat 64 cap ∧ cap + 1 < 2 ^ 64 ∧
      H.block m d (cap + 1) := by
  obtain ⟨_, _, u, v, _, _, texts⟩ := h
  exact texts.shape (.tail _ (.tail _ mem))

/-- The result code is stored, and the strings of the state are written one after the
other. -/
structure Recording (p : Permissions) (H : Heap (Data p)) (R : List (Word × Nat)) (st code : Word)
    (c : Nat) (ts : List Text) (m1 m : Memory) : Prop where
  /-- The mode is still valid. -/
  mode : readLE m st 4 = 0#64
  /-- The result code. -/
  result : readLE m (st + 4#64) 4 = code
  /-- The strings. -/
  texts : Texts p H R c ts m1 m

/-- The code of the function stores the result code itself. -/
theorem Desk.stored (desk : Desk p H R sp st a b m1) (h : Texts p H R c [y, x] m1 m)
    (x1 : x.at_ = a) (y1 : y.at_ = b) (fresh : FreshState p H st m)
    (stores : Changes [(st + 4#64, 4)] m heap) (now : readLE heap (st + 4#64) 4 = code) :
    Recording p H R st code c [y, x] m1 heap ∧ readLE heap (st + 8#64) 8 = st + 24#64 ∧
      readLE heap (st + 40#64) 8 = st + 56#64 := by
  obtain ⟨object, taken, mode, reason, message⟩ := fresh
  have step : Since H [] [(st + 4#64, 4)] 0 m heap :=
    .changes stores (by simpa using taken.field 4 4 (by decide))
  refine ⟨⟨by rv_fact, now, h.quiet step ?_ ?_⟩, by rv_fact, by rv_fact⟩
  · obtain ⟨r, mem, part⟩ := desk.stateIn
    simpa using ⟨r.1, r.2, mem, (show Part (st + 4#64, 4) (st, 72) by region).trans part⟩
  · simpa [x1, y1] using ⟨desk.stateTwo.mono (by region), desk.stateOne.mono (by region)⟩

/-- A call of `_M_assign` that copies the string `x` to `d` inside the state. -/
private theorem assign {d : Word} (h : Recording p H R st code c ts m1 m) (mem : x ∈ ts)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (stateTaken : H.Owned m1 st 72) (stateGap : Apart (below sp) (st, 72))
    (off : Apart (d, 32) (st, 8))
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (below sp) (d, 32))
    (empty : readLE m d 8 = d + 16#64) (source : Owned p.readable p.writable 8 (x.at_, 32))
    (offs : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (small : x.size + 1 ≤ 57344) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = d) (w11 : w 11 = x.at_) :
    Leads p lib ⟨coreRV64StringAssignBase, w, m⟩
      (Handed H ⟨coreRV64StringAssignBase, w, m⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = x.size ∧
          Recording p H R st code (c + 1) (t :: ts) m1 heap) := by
  have part : Part (sp - 4176#64, 4176) (below sp) := by region
  have inner : H.Owned m (sp - 4176#64) 4176 := taken_part (h.texts.step.owned stackTaken) part
  have site : AssignSite p H x.size w m := by
    refine ⟨w1, ?_, ?_, ?_⟩ <;> simp only [w2, w10, w11]
    · region
    · exact inner
    · exact (h.texts.source mem own taken (s := below sp) stackTaken gap empty source
        (offs x mem).2 (offs x mem).1 small room).part part
  refine (leads_assign host linked heaps site).mono ?_
  rintro t ⟨back, _, step, bs, string, new⟩
  rw [w2, w10] at step
  rw [w10] at string
  have step : Since H [] [(d, 32), below sp] 1 m t.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr part⟩)
  obtain ⟨mode, result, texts⟩ := h
  have copy := step.copy ((texts.step.owned stateTaken).head 8 (by decide)) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨off, stateGap.mono_right (.head (by decide))⟩)
  refine ⟨back, step.keeps, step, ⟨d, x.size, bs⟩, rfl, rfl, by rv_fact, by rv_fact,
    texts.push step ?_ ?_ string new taken fun u mem => (offs u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => offs u mem

/-- The code of the function copies the reason with `_M_assign`. The copy has the
same length. -/
theorem Desk.reasonCopied (desk : Desk p H R sp st a b m1)
    (h : Recording p H R st code c [y, x] m1 m) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (small : x.size + 1 ≤ 57344) (reason : readLE m (st + 8#64) 8 = st + 24#64)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = st + 8#64) (w11 : w 11 = a) :
    Leads p lib ⟨coreRV64StringAssignBase, w, m⟩
      (Handed H ⟨coreRV64StringAssignBase, w, m⟩ [(st + 8#64, 32), below sp] fun _ heap =>
        Since H [] [(st + 8#64, 32), below sp] 1 m heap ∧
        ∃ u : Text, u.at_ = st + 8#64 ∧ u.size = x.size ∧
          Recording p H R st code (c + 1) [u, y, x] m1 heap) := by
  have part : Part (st + 8#64, 32) (st, 72) := by region
  have object := desk.state
  refine assign h (by simp) host linked heaps desk.stack desk.stackTaken desk.stackIn
    desk.stateTaken desk.stateGap (by region) (by region) (desk.stateTaken.field 8 32 (by decide))
    (desk.stateIn.imp fun r two => ⟨two.1, part.trans two.2⟩) (desk.stateGap.mono_right part)
    (by rw [reason, BitVec.add_assoc]; rfl) (x1 ▸ desk.one) ?_ small room w1 w2 w10 (x1 ▸ w11)
  simpa [x1, y1] using ⟨⟨desk.stateTwo.mono part, desk.twoGap⟩, desk.stateOne.mono part,
    desk.oneGap⟩

/-- The code of the function copies the message with `_M_assign`. The copy has the
same length. -/
theorem Desk.messageCopied {u : Text} (desk : Desk p H R sp st a b m1)
    (h : Recording p H R st code c [u, y, x] m1 m) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (u1 : u.at_ = st + 8#64) (small : y.size + 1 ≤ 57344)
    (message : readLE m (st + 40#64) 8 = st + 56#64)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = st + 40#64) (w11 : w 11 = b) :
    Leads p lib ⟨coreRV64StringAssignBase, w, m⟩
      (Handed H ⟨coreRV64StringAssignBase, w, m⟩ [(st + 40#64, 32), below sp] fun _ heap =>
        Since H [] [(st + 40#64, 32), below sp] 1 m heap ∧
        ∃ v : Text, v.at_ = st + 40#64 ∧ v.size = y.size ∧
          Recording p H R st code (c + 1) [v, u, y, x] m1 heap) := by
  have part : Part (st + 40#64, 32) (st, 72) := by region
  have other : Part (st + 8#64, 32) (st, 72) := by region
  have object := desk.state
  have two : Apart (st + 40#64, 32) (st + 8#64, 32) := by region
  refine assign h (by simp) host linked heaps desk.stack desk.stackTaken desk.stackIn
    desk.stateTaken desk.stateGap (by region) (by region) (desk.stateTaken.field 40 32 (by decide))
    (desk.stateIn.imp fun r two => ⟨two.1, part.trans two.2⟩) (desk.stateGap.mono_right part)
    (by rw [message, BitVec.add_assoc]; rfl) (y1 ▸ desk.two) ?_ small room w1 w2 w10 (y1 ▸ w11)
  simpa [x1, y1, u1] using ⟨⟨two, desk.stateGap.mono_right other⟩, ⟨desk.stateTwo.mono part,
    desk.twoGap⟩, desk.stateOne.mono part, desk.oneGap⟩

/-- The code of the function copies the reason with `_M_assign`. -/
theorem Desk.copyReason (desk : Desk p H R sp st a b m1)
    (h : Recording p H R st code c [y, x] m1 m) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (small : x.size + 1 ≤ 57344) (reason : readLE m (st + 8#64) 8 = st + 24#64)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = st + 8#64) (w11 : w 11 = a) :
    Leads p lib ⟨coreRV64StringAssignBase, w, m⟩
      (Handed H ⟨coreRV64StringAssignBase, w, m⟩ [(st + 8#64, 32), below sp] fun _ heap =>
        Since H [] [(st + 8#64, 32), below sp] 1 m heap ∧
        ∃ u : Text, u.at_ = st + 8#64 ∧ Recording p H R st code (c + 1) [u, y, x] m1 heap) :=
  (desk.reasonCopied h x1 y1 small reason host linked heaps room w1 w2 w10 w11).mono
    fun _ ⟨back, keeps, step, t, at_, _, now⟩ =>
    ⟨back, keeps, step, t, at_, now⟩

/-- The code of the function copies the message with `_M_assign`. -/
theorem Desk.copyMessage {u : Text} (desk : Desk p H R sp st a b m1)
    (h : Recording p H R st code c [u, y, x] m1 m) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (u1 : u.at_ = st + 8#64) (small : y.size + 1 ≤ 57344)
    (message : readLE m (st + 40#64) 8 = st + 56#64)
    (host : Host p lib cell m) (linked : Linked p CoreBlockRV64.image m)
    (heaps : lib.Covers (heapLibrary H)) (room : ∃ j, H.room m (j + 1))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = st + 40#64) (w11 : w 11 = b) :
    Leads p lib ⟨coreRV64StringAssignBase, w, m⟩
      (Handed H ⟨coreRV64StringAssignBase, w, m⟩ [(st + 40#64, 32), below sp] fun _ heap =>
        Since H [] [(st + 40#64, 32), below sp] 1 m heap ∧
        ∃ v : Text, v.at_ = st + 40#64 ∧
          Recording p H R st code (c + 1) [v, u, y, x] m1 heap) :=
  (desk.messageCopied h x1 y1 u1 small message host linked heaps room w1 w2 w10 w11).mono
    fun _ ⟨back, keeps, step, t, at_, _, now⟩ =>
    ⟨back, keeps, step, t, at_, now⟩

/-- The strings of the state are short when the mode is set. -/
theorem Recording.short {u v : Text} {ts : List Text}
    (h : Recording p H R st code c (v :: u :: ts) m1 m) (u1 : u.at_ = st + 8#64)
    (v1 : v.at_ = st + 40#64) (small : u.size + 1 ≤ 57344 ∧ v.size + 1 ≤ 57344)
    (stores : Changes [(st, 4)] m heap) : ShortState st heap := by
  obtain ⟨one, two⟩ := short_state (u1 ▸ h.texts.live u (by simp)) (v1 ▸ h.texts.live v (by simp))
    small
  unfold ShortState
  rw [show readLE heap (st + 16#64) 8 = readLE m (st + 16#64) 8 by rv_fact,
    show readLE heap (st + 48#64) 8 = readLE m (st + 48#64) 8 by rv_fact]
  exact ⟨one, two⟩

/-- The code of the function sets the mode itself. -/
theorem Desk.recorded {u v : Text} (desk : Desk p H R sp st a b m1)
    (h : Recording p H R st code c [v, u, y, x] m1 m) (x1 : x.at_ = a) (y1 : y.at_ = b)
    (u1 : u.at_ = st + 8#64) (v1 : v.at_ = st + 40#64)
    (stores : Changes [(st, 4)] m heap) (now : readLE heap st 4 = 1#64) :
    Recorded p H R st code c [y, x] m1 heap := by
  obtain ⟨_, result, texts⟩ := h
  have step : Since H [] [(st, 4)] 0 m heap :=
    .changes stores (by simpa using (texts.step.owned desk.stateTaken).head 4 (by decide))
  refine ⟨now, by rv_fact, u, v, u1, v1, texts.quiet step ?_ ?_⟩
  · obtain ⟨r, mem, part⟩ := desk.stateIn
    simpa using ⟨r.1, r.2, mem, (show Part (st, 4) (st, 72) by region).trans part⟩
  · simpa [x1, y1, u1, v1] using ⟨(by region : Apart (st, 4) (st + 40#64, 32)),
      (by region : Apart (st, 4) (st + 8#64, 32)), desk.stateTwo.mono (by region),
      desk.stateOne.mono (by region)⟩

/-- Both strings are returned. -/
theorem Recorded.finish (h : Recorded p H R st code c [] m1 m) :
    Since H [] R c m1 m ∧ RejectedState p H st code m1 m := by
  obtain ⟨mode, result, u, v, u1, v1, texts⟩ := h
  exact ⟨texts.step, texts.rejected u1 v1 mode result⟩

end BtcLean.Impl.ISA.RV64.Chain
