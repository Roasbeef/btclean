import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # Memory that a call leaves alone

  A list of changed ranges cannot describe a call into the Go runtime, because
  the runtime also writes to its own records. Such a call names the ranges that
  it keeps. Five predicates cover this:

  * `Spares l rs m heap`: the ranges of `l` are the same outside `rs`.
  * `Still I start m`: the addresses in `I` have their first values. `I` can
    be any set, such as all headers of a chain.
  * `Away r l`: the range `r` meets no range of `l`.
  * `Skirts I w`: no range of `w` holds an address of `I`.
  * `Covered rs w`: every range of `rs` is part of a range of `w`.

  The predicate `Same r m heap` says that one range is unchanged. It moves
  facts about whole objects from one memory to the next.

  Checked claims:
  * A read inside a kept range gives the older value.
  * A read of the set `I` gives the first value.
  * An unchanged range gives the same reads and the same number.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Outside `rs`, the ranges of `l` have the same bytes in both memories. -/
def Spares (l rs : List (Word × Nat)) (m heap : Memory) : Prop :=
  ∀ r ∈ l, ∀ x, Hits r x → Outside rs x → heap x = m x

/-- The addresses in `I` have the values that they have in `start`. -/
def Still (I : Word → Prop) (start m : Memory) : Prop := ∀ x, I x → m x = start x

/-- Every address of the range is in `I`. -/
def Within (I : Word → Prop) (r : Word × Nat) : Prop := ∀ x, Hits r x → I x

/-- The range meets no range of the list. -/
def Away (r : Word × Nat) (l : List (Word × Nat)) : Prop := ∀ s ∈ l, Apart r s

/-- Every range of `rs` is part of a range of `w`. -/
def Covered (rs w : List (Word × Nat)) : Prop := ∀ r ∈ rs, ∃ q ∈ w, Part r q

/-- No range of the list holds an address in `I`. -/
def Skirts (I : Word → Prop) (w : List (Word × Nat)) : Prop := ∀ r ∈ w, ∀ x, I x → ¬Hits r x

/-- The range has the same bytes in both memories. -/
def Same (r : Word × Nat) (m heap : Memory) : Prop := ∀ x, Hits r x → heap x = m x

variable {I J : Word → Prop} {l rs w : List (Word × Nat)} {m heap start : Memory} {a : Word}
  {n : Nat} {r s t : Word × Nat}

/-- Equal bytes give equal reads. -/
theorem read_agree (h : ∀ x, Hits (a, n) x → heap x = m x) : readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun x hit => h x (lt_trans hit (Nat.lt_succ_self n))]
    have last := h _ (hits_offset (a := a) (Nat.lt_succ_self n))
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n))) last

/-- A read inside a kept range. -/
theorem read_spares (h : Spares l rs m heap) (part : Part (a, n) r) (mem : r ∈ l)
    (clear : Clear rs a n) : readLE heap a n = readLE m a n := by
  refine read_agree fun x hit => h r mem x (part x hit) (outside_iff.mpr fun q own other => ?_)
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact absurd (clear q own i lt) (not_le.mpr other)

/-- A read of addresses that keep their first values. -/
theorem read_still (h : Still I start m) (own : Within I r) (part : Part (a, n) r) :
    readLE m a n = readLE start a n := read_agree fun x hit => h x (own x (part x hit))

/-- An entry of a list that the range avoids. -/
theorem away_pick (h : Away t l) (i : Nat) (at_ : l[i]? = some s) (one : Part r t)
    {q : Word × Nat} (two : Part q s) : Apart r q :=
  apart_parts (h s (List.mem_of_getElem? at_)) one two

/-- An entry of a list that avoids `I`. -/
theorem skirts_pick (h : Skirts I w) (own : Within I t) (i : Nat) (at_ : w[i]? = some s)
    (one : Part r s) {q : Word × Nat} (two : Part q t) : Apart r q :=
  fun x hit other => h s (List.mem_of_getElem? at_) x (own x (two x other)) (one x hit)

/-- A part of a set. -/
theorem Within.part (h : Within I s) (part : Part r s) : Within I r := fun x hit => h x (part x hit)

/-- Nothing is near an empty list. -/
theorem away_nil : Away r [] := fun _ mem => by cases mem

/-- One more range to avoid. -/
theorem away_cons (h : Apart r s) (k : Away r l) : Away r (s :: l) :=
  List.forall_mem_cons.mpr ⟨h, k⟩

/-- A range is unchanged in the same memory. -/
theorem same_refl : Same r m m := fun _ _ => rfl

/-- A store outside the range keeps it. -/
theorem same_store {older : Memory} (h : Same r m older) (apart : Apart (a, n) r) (v : Word) :
    Same r m (storeLE n older a v) := fun x hit => by
  refine Eq.trans ?_ (h x hit)
  exact ite_eq_right fun own => apart x own hit

/-- So do changes outside the range. -/
theorem same_changes {older : Memory} (h : Same r m older) (c : Changes rs older heap)
    (away : Away r rs) : Same r m heap := fun x hit =>
  (c x (outside_iff.mpr fun s mem other => away s mem x hit other)).trans (h x hit)

/-- So does a call that keeps a range around it. -/
theorem same_spares {older : Memory} (h : Same r m older) (c : Spares l rs older heap)
    (part : Part r s) (mem : s ∈ l) (away : Away r rs) : Same r m heap := fun x hit =>
  (c s mem x (part x hit) (outside_iff.mpr fun s mem other => away s mem x hit other)).trans
    (h x hit)

/-- Two memories with the same inputs agree on every range of inputs. -/
theorem same_still (h : Still I start m) (k : Still I start heap) (own : Within I r) :
    Same r m heap := fun x hit => (k x (own x hit)).trans (h x (own x hit)).symm

/-- An unchanged range gives the same reads. -/
theorem Same.read (h : Same r m heap) (part : Part (a, n) r) : readLE heap a n = readLE m a n :=
  read_agree fun x hit => h x (part x hit)

/-- It gives the same bytes. -/
theorem Same.byte (h : Same (a, n) m heap) {i : Nat} (lt : i < n) :
    heap (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) := h _ (hits_offset lt)

/-- It gives the same number. -/
theorem Same.number (h : Same (a, n) m heap) : number heap a n = number m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Symbolic.number, Symbolic.number, h.byte (Nat.lt_succ_self n),
      ih fun x hit => h x (lt_trans hit (Nat.lt_succ_self n))]

/-- An empty range meets no other range. -/
theorem apart_empty (a : Word) (s : Word × Nat) : Apart (a, 0) s :=
  fun _ hit => absurd hit (Nat.not_lt_zero _)

/-- An empty range has all permissions. -/
theorem owned_empty {read write : Word → Prop} (al : Nat) : Owned read write al (0#64, 0) :=
  ⟨⟨Nat.zero_mod _, by decide, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, by decide,
    fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

end BtcLean.Impl.ISA.Symbolic
