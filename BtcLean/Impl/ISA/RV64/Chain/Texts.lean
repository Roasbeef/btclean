import BtcLean.Impl.ISA.RV64.Chain.StateInvalid

/-!
  # The strings of a reject path in Core on RV64

  A reject path builds two strings on the stack, copies them into the state
  and returns the first two. `Texts` keeps track of the strings that exist
  and of the changes since the path began.

  Checked claims:
  * `Texts.quiet`, `Texts.push`, `Texts.pop`: a step that leaves the strings
    alone, a step that builds a string and a step that returns one.
  * `Texts.source`: a string on the stack can be copied.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {m1 m heap : Memory} {a : Word} {n c d : Nat}
  {bs R T : List (Word × Nat)} {s : Word × Nat}

/-- Only writable bytes have changed since the memory `m`. The tactics carry this fact
along with every step. -/
def Later (p : Permissions) (m heap : Memory) : Prop := Frozen p m heap

/-- Nothing has changed. -/
theorem Later.refl : Later p m m := Frozen.refl

/-- One more step. -/
theorem Later.frozen (h : Later p m1 m) (keep : Frozen p m heap) : Later p m1 heap :=
  Frozen.trans h keep

/-- A string object: its address, its length and its block on the heap. -/
structure Text where
  /-- The address of the object. -/
  at_ : Word
  /-- The length. -/
  size : Nat
  /-- The block, if there is one. -/
  blocks : List (Word × Nat)

variable {t : Text} {ts us vs : List Text}

/-- The strings `ts` exist. Since the memory `m1` only the ranges `R` and new
blocks have changed. -/
structure Texts (p : Permissions) (H : Heap (Data p)) (R : List (Word × Nat)) (c : Nat)
    (ts : List Text) (m1 m : Memory) : Prop where
  /-- The changes. -/
  step : Since H [] R c m1 m
  /-- The strings. -/
  live : ∀ t ∈ ts, StringAt p H t.at_ t.size t.blocks m
  /-- Their blocks are new. -/
  new : ∀ t ∈ ts, ∀ q ∈ t.blocks, Unused H m1 q
  /-- The objects were in use. -/
  slot : ∀ t ∈ ts, H.Owned m1 t.at_ 32
  /-- The objects and the blocks are apart. -/
  apart : ts.Pairwise fun t u => Apart (t.at_, 32) (u.at_, 32) ∧
    ∀ q ∈ t.blocks, ∀ r ∈ u.blocks, Apart q r

/-- A string survives the return of other blocks. -/
theorem StringAt.past {gone : List (Word × Nat)} (h : StringAt p H a n bs m)
    (step : Since H gone T c m heap) (own : H.Owned m a 32) (gap : ∀ q ∈ T, Apart q (a, 32))
    (away : ∀ g ∈ gone, Apart g (a, 32)) (others : ∀ q ∈ bs, ∀ g ∈ gone, q.1 ≠ g.1) :
    StringAt p H a n bs heap := by
  obtain ⟨size, d, ptr, place⟩ := h
  have copy : Copy m heap a a 32 := fun _ lt =>
    step.keeps.byte own (fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (away q mem).reads
      · exact (gap q mem).reads) lt
  refine ⟨by rv_fact, d, by rv_fact, ?_⟩
  rcases place with short | ⟨cap, rfl, fit, small, room, nonzero, mine, live, off⟩
  · exact .inl short
  · exact .inr ⟨cap, rfl, fit, small, by rv_fact, nonzero, mine,
      step.blocks d _ (by omega) nonzero live fun g mem => others _ (.head _) g mem, off⟩

/-- No string exists yet. -/
theorem Texts.start (step : Since H [] R c m1 m) : Texts p H R c [] m1 m :=
  ⟨step, by simp, by simp, by simp, .nil⟩

/-- A step that leaves the strings alone. -/
theorem Texts.quiet (h : Texts p H R c ts m1 m) (step : Since H [] T d m heap)
    (inside : ∀ q ∈ T, ∃ r ∈ R, Part q r) (gap : ∀ t ∈ ts, ∀ q ∈ T, Apart q (t.at_, 32)) :
    Texts p H R (c + d) ts m1 heap :=
  ⟨h.step.trans step (by simp) fun q mem => .inl (inside q mem),
    fun t mem => (h.live t mem).since step (h.step.owned (h.slot t mem)) (gap t mem), h.new, h.slot,
    h.apart⟩

/-- A step that builds a string. -/
theorem Texts.push (h : Texts p H R c ts m1 m) (step : Since H [] T d m heap)
    (inside : ∀ q ∈ T, ∃ r ∈ R, Part q r) (gap : ∀ t ∈ ts, ∀ q ∈ T, Apart q (t.at_, 32))
    (text : StringAt p H t.at_ t.size t.blocks heap) (new : ∀ q ∈ t.blocks, Unused H m q)
    (slot : H.Owned m1 t.at_ 32) (slots : ∀ u ∈ ts, Apart (t.at_, 32) (u.at_, 32)) :
    Texts p H R (c + d) (t :: ts) m1 heap := by
  have rest := h.quiet step inside gap
  refine ⟨rest.step, ?_, ?_, ?_, List.pairwise_cons.mpr ⟨fun u mem => ⟨slots u mem, ?_⟩, h.apart⟩⟩
  · exact List.forall_mem_cons.mpr ⟨text, rest.live⟩
  · exact List.forall_mem_cons.mpr ⟨fun q mem => (new q mem).since h.step, h.new⟩
  · exact List.forall_mem_cons.mpr ⟨slot, h.slot⟩
  · exact fun q first r second => (new q first).apart ((h.live u mem).used r second).2

/-- A step that returns the block of a string. -/
theorem Texts.pop (h : Texts p H R c (us ++ t :: vs) m1 m) (step : Since H t.blocks T d m heap)
    (inside : ∀ q ∈ T, ∃ r ∈ R, Part q r)
    (gap : ∀ u ∈ us ++ vs, ∀ q ∈ T, Apart q (u.at_, 32)) :
    Texts p H R (c + d) (us ++ vs) m1 heap := by
  have mine : t ∈ us ++ t :: vs := by simp
  have sub : (us ++ vs).Sublist (us ++ t :: vs) :=
    (List.sublist_cons_self t vs).append_left us
  have apart := (List.pairwise_middle (fun {t u} two =>
    ⟨two.1.symm, fun q first r second => (two.2 r second q first).symm⟩)).mp h.apart
  have others := (List.pairwise_cons.mp apart).1
  refine ⟨h.step.trans step (fun q mem => ⟨((h.live t mine).used q mem).1, h.new t mine q mem⟩)
    fun q mem => .inl (inside q mem), fun u mem => ?_, fun u mem => h.new u (sub.subset mem),
    fun u mem => h.slot u (sub.subset mem), h.apart.sublist sub⟩
  have old := sub.subset mem
  refine (h.live u old).past step (h.step.owned (h.slot u old)) (gap u mem)
    (fun g gone => (h.new t mine g gone).apart (h.slot u old)) fun q block g gone eq => ?_
  have off := (others u mem).2 g gone q block
  have one := ((h.live u old).used q block).1
  have two := ((h.live t mine).used g gone).1
  refine off q.1 ?_ ?_
  · rw [Hits, eq, BitVec.sub_self]
    exact two
  · rw [Hits, BitVec.sub_self]
    exact one

/-- A string on the stack can be copied into an empty string. -/
theorem Texts.source (h : Texts p H R c ts m1 m) (mem : t ∈ ts)
    (object : Owned p.readable p.writable 8 (a, 32)) (taken : H.Owned m1 a 32)
    (stack : H.Owned m1 s.1 s.2) (gap : Apart s (a, 32)) (empty : readLE m a 8 = a + 16#64)
    (own : Owned p.readable p.writable 8 (t.at_, 32)) (sourceGap : Apart s (t.at_, 32))
    (apart : Apart (a, 32) (t.at_, 32)) (small : t.size + 1 ≤ 57344)
    (room : ∃ k, H.room m (k + 1)) : Source p H a t.at_ s t.size m :=
  ⟨object, h.step.owned taken, gap, empty, own, h.step.owned (h.slot t mem), sourceGap, apart,
    ⟨t.blocks, h.live t mem, fun q block =>
      ⟨((h.new t mem q block).apart stack).symm, ((h.new t mem q block).apart taken).symm⟩⟩,
    small, room⟩

/-- The two strings of a rejected state. -/
theorem Texts.record {st code : Word} (h : Texts p H R c ts m1 m) (step : Since H [] T d m heap)
    (inside : ∀ q ∈ T, ∃ r ∈ R, Part q r) (gap : ∀ t ∈ ts, ∀ q ∈ T, Apart q (t.at_, 32))
    (rejected : RejectedState p H st code m heap) (taken : H.Owned m1 st 72)
    (slots : ∀ t ∈ ts, Apart (st, 72) (t.at_, 32)) :
    ∃ x y : Text, x.at_ = st + 8#64 ∧ y.at_ = st + 40#64 ∧
      Texts p H R (c + d) (y :: x :: ts) m1 heap := by
  obtain ⟨_, _, n, k, bs, cs, reason, message, one, two, apart⟩ := rejected
  have rest := h.quiet step inside gap
  refine ⟨⟨st + 8#64, n, bs⟩, ⟨st + 40#64, k, cs⟩, rfl, rfl, rest.step, ?_, ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨message, List.forall_mem_cons.mpr ⟨reason, rest.live⟩⟩
  · exact List.forall_mem_cons.mpr ⟨fun q mem => (two q mem).since h.step,
      List.forall_mem_cons.mpr ⟨fun q mem => (one q mem).since h.step, h.new⟩⟩
  · exact List.forall_mem_cons.mpr ⟨taken.field 40 32 (by decide),
      List.forall_mem_cons.mpr ⟨taken.field 8 32 (by decide), h.slot⟩⟩
  · refine List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
      ⟨⟨(by region : Apart (st + 40#64, 32) (st + 8#64, 32)), apart⟩, fun u mem => ?_⟩,
      List.pairwise_cons.mpr ⟨fun u mem => ?_, h.apart⟩⟩
    · have off := slots u mem
      exact ⟨off.mono (by region : Part (st + 40#64, 32) (st, 72)), fun q first r second =>
        (two q first).apart ((h.live u mem).used r second).2⟩
    · have off := slots u mem
      exact ⟨off.mono (by region : Part (st + 8#64, 32) (st, 72)), fun q first r second =>
        (one q first).apart ((h.live u mem).used r second).2⟩

/-- Only the strings of the state are left. -/
theorem Texts.rejected {st code : Word} {x y : Text} (h : Texts p H R c [y, x] m1 m)
    (one : x.at_ = st + 8#64) (two : y.at_ = st + 40#64) (mode : readLE m st 4 = 1#64)
    (result : readLE m (st + 4#64) 4 = code) : RejectedState p H st code m1 m := by
  have live := h.live
  have new := h.new
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one,
    two] at live new
  exact ⟨mode, result, x.size, y.size, x.blocks, y.blocks, live.2, live.1, new.2, new.1,
    ((List.pairwise_cons.mp h.apart).1 x (.head _)).2⟩

/-- A fresh state survives steps elsewhere. -/
theorem FreshState.since (h : FreshState p H a m) (step : Since H [] T c m heap)
    (gap : ∀ q ∈ T, Apart q (a, 72)) : FreshState p H a heap := by
  obtain ⟨object, taken, mode, reason, message⟩ := h
  have := step.copy taken gap
  exact ⟨object, step.owned taken, by rv_fact, by rv_fact, by rv_fact⟩

/-- Steps that cost less than the room of the start leave the rest. -/
theorem Texts.room (h : Texts p H R c ts m1 m) (all : ∃ k, H.room m1 (k + d)) (e : Nat)
    (le : c + e ≤ d) : ∃ k, H.room m (k + e) :=
  h.step.left (all.imp fun k all => room_fewer (n := d - (c + e)) (by
    rwa [Nat.add_assoc, Nat.add_sub_cancel' le]))

/-- The rejection of the state is also new for an earlier memory. -/
theorem RejectedState.before {st code : Word} {S : List (Word × Nat)}
    (h : RejectedState p H st code m heap) (step : Since H [] S c m1 m) :
    RejectedState p H st code m1 heap := by
  obtain ⟨mode, result, n, k, bs, cs, one, two, new, new', apart⟩ := h
  exact ⟨mode, result, n, k, bs, cs, one, two, fun q mem => (new q mem).since step,
    fun q mem => (new' q mem).since step, apart⟩

end BtcLean.Impl.ISA.RV64.Chain
