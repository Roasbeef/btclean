import BtcLean.Impl.ISA.Reflect.Storage
import BtcLean.Impl.ISA.Tape.Content
import BtcLean.Impl.ISA.Tape.Part

/-!
  # Symbolic contents of eight bytes of memory

  The eight bytes are divided into parts of the same size. A load of the same size returns the
  contents of the part. Other loads write down shifts and masks.

  Checked claims:
  * A load returns the described value, and a store leads to the described bytes.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq nth update nth_update)

/-- Eight bytes of memory. -/
structure Slot where
  /-- The number of bytes of a part. -/
  width : Nat
  /-- The parts, least significant part first. -/
  parts : List Content
  deriving Repr, Inhabited, Lean.ToExpr

namespace Slot

/-- The bytes fit the description. -/
def Holds (W : World) (t : Log) (w : Word) (s : Slot) : Prop :=
  0 < s.width ∧ ∀ j, s.width * j + s.width ≤ 8 →
    (nth .top j s.parts).Holds W t (part (8 * (s.width * j)) (8 * s.width) w)

/-- Nothing is known. -/
def unknown : Slot := ⟨8, []⟩

/-- A whole word. -/
def whole (c : Content) : Slot := ⟨8, [c]⟩

/-- The second description follows from the first. -/
def fits (s : Slot) (s' : Slot) : Bool := match s'.parts with
  | [] => Nat.blt 0 s'.width
  | parts => s.width.beq s'.width && row s.parts parts
where
  /-- The parts fit. -/
  row : List Content → List Content → Bool
    | _, [] => true
    | [], _ :: _ => false
    | a :: as, b :: bs => match a.fits b with
      | true => row as bs
      | false => false

/-- Some bits of a word. -/
def extract (t : Log) (c : Content) (lo len : Nat) : Log × Content := match c with
  | .low x => match lo.beq 0 && len.beq 32 with
    | true => (t, .ofOperand x)
    | false => (t, .top)
  | c =>
    Log.next (c.apply t .right (.const lo)) fun t c => c.apply t .and (.const (1 <<< len - 1))

/-- The word that consists of `n + 1` parts. -/
def gather (t : Log) (s : Slot) (i : Nat) : Nat → Log × Content
  | 0 => (t, nth .top i s.parts)
  | n + 1 => Log.next (gather t s i n) fun t low =>
    Log.next ((nth .top (i + (n + 1)) s.parts).apply t .left (.const (8 * s.width * (n + 1))))
      fun t high => low.apply t .or high

/-- The whole word if only its first half is known. -/
def half (s : Slot) (k width : Nat) : Option Content :=
  match s.width.beq 4 && (width.beq 8 && k.beq 0) with
  | true => match nth .top 1 s.parts with
    | .top => (nth .top 0 s.parts).operand.map .low
    | _ => none
  | false => none

/-- Load `width` bytes at an offset. -/
def load (t : Log) (s : Slot) (k width : Nat) : Log × Content := match s.width.beq width with
  | true => match (k % width).beq 0 with
    | true => (t, nth .top (k / width) s.parts)
    | false => (t, .top)
  | false => match Nat.ble (k % s.width + width) s.width &&
      Nat.ble (s.width * (k / s.width) + s.width) 8 with
    | true => extract t (nth .top (k / s.width) s.parts) (8 * (k % s.width)) (8 * width)
    | false => match (k % s.width).beq 0 && width.beq (s.width * (width / s.width - 1 + 1)) with
      | true => match half s k width with
        | some c => (t, c)
        | none => gather t s (k / s.width) (width / s.width - 1)
      | false => (t, .top)

/-- Divide a slot into `n` parts of `width` bytes. -/
def divide (t : Log) (s : Slot) (width : Nat) : Nat → Log × List Content
  | 0 => (t, [])
  | n + 1 => Log.next (divide t s width n) fun t parts =>
    Log.next (load t s (width * n) width) fun t c =>
      c.force fun c => (t, List.append parts [c])

/-- Store `width` bytes at an offset. -/
def store (t : Log) (s : Slot) (k width : Nat) (c : Content) : Log × Slot :=
  match width.beq 8 && k.beq 0 with
  | true => (t, whole c)
  | false => match (k % width).beq 0 with
    | false => (t, ⟨width, []⟩)
    | true => Log.next (c.apply t .and (.const (1 <<< (8 * width) - 1))) fun t c =>
      match s.width.beq width with
      | true => (t, ⟨width, update c (k / width) s.parts⟩)
      | false => Log.next (divide t s width (8 / width)) fun t parts =>
        (t, ⟨width, update c (k / width) parts⟩)

/-- Evaluate a list of contents. -/
def forceParts {α : Type} : List Content → (List Content → α) → α
  | [], k => k []
  | c :: rest, k => c.force fun c => forceParts rest fun rest => k (c :: rest)

/-- Evaluate a description. -/
def force {α : Type} (s : Slot) (k : Slot → α) : α :=
  forceNat s.width fun width => forceParts s.parts fun parts => k ⟨width, parts⟩

/-- Evaluation does not change the list. -/
theorem forceParts_eq {α : Type} (l : List Content) (k : List Content → α) :
    forceParts l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons c rest ih => rw [forceParts, Content.force_eq, ih]

/-- Evaluation does not change the description. -/
theorem force_eq {α : Type} (s : Slot) (k : Slot → α) : s.force k = k s := by
  rw [force, forceNat_eq, forceParts_eq]

variable {W : World} {t t' : Log} {s s' : Slot} {w v : Word} {c : Content} {k n lo len i : Nat}

/-- The description fits in a longer log. -/
theorem Holds.later (h : s.Holds W t w) (more : t.Extends W.calls W.inputs t') :
    s.Holds W t' w := ⟨h.1, fun j lt => (h.2 j lt).later more⟩

private theorem top_nth (j : Nat) : nth Content.top j [] = .top := by cases j <;> rfl

/-- Nothing is wrong. -/
theorem empty_holds {width : Nat} (pos : 0 < width) : (⟨width, []⟩ : Slot).Holds W t w :=
  ⟨pos, fun j _ => by rw [top_nth]; trivial⟩

private theorem nth_left {ps qs : List Content} : ∀ {j : Nat}, j < ps.length →
    nth .top j (ps ++ qs) = nth .top j ps := by
  induction ps with
  | nil => exact fun h => absurd h (Nat.not_lt_zero _)
  | cons p ps ih =>
    intro j h
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem nth_last {ps : List Content} : nth .top ps.length (ps ++ [c]) = c := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

/-- A whole word fits its description. -/
theorem whole_holds (h : c.Holds W t w) : (whole c).Holds W t w := by
  refine ⟨show 0 < 8 by decide, fun j lt => ?_⟩
  change 8 * j + 8 ≤ 8 at lt
  obtain rfl : j = 0 := by omega
  change c.Holds W t (part 0 64 w)
  rwa [part_whole]

/-- The last four bytes of a word. -/
theorem second_holds {m : Memory} {x : Word} (h : c.Holds W t (readLE m (x + 4) 4)) :
    (⟨4, [.top, c]⟩ : Slot).Holds W t (readLE m x 8) := by
  refine ⟨show 0 < 4 by decide, fun j lt => ?_⟩
  dsimp only at lt ⊢
  match j, lt with
  | 0, _ => trivial
  | 1, _ =>
    have := read_part (m := m) (x := x) (k := 4) (n := 4) le_rfl
    change c.Holds W t (part (8 * 4) (8 * 4) _)
    rw [← this]
    exact h

/-- The first bytes of a word. -/
theorem first_holds {width : Nat} {m : Memory} {x : Word} (pos : 0 < width) (_ : width ≤ 8)
    (h : c.Holds W t (readLE m x width)) : (⟨width, [c]⟩ : Slot).Holds W t (readLE m x 8) := by
  refine ⟨pos, fun j lt => ?_⟩
  cases j with
  | zero =>
    have := read_part (m := m) (x := x) (k := 0) (n := width) (by omega)
    rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _] at this
    change c.Holds W t (part (8 * (width * 0)) (8 * width) _)
    rw [Nat.mul_zero, ← this]
    exact h
  | succ j =>
    change Content.Holds W t _ (nth .top j [])
    rw [top_nth]
    trivial

private theorem row_nth : ∀ {as bs : List Content}, fits.row as bs = true → ∀ j,
    (nth .top j as).fits (nth .top j bs) = true
  | _, [], _, j => by
    rw [top_nth]
    rfl
  | [], _ :: _, h, _ => by contradiction
  | a :: as, b :: bs, h, j => by
    unfold fits.row at h
    split at h
    · cases j with
      | zero => assumption
      | succ j => exact row_nth h j
    · contradiction

/-- A weaker description fits the same bytes. -/
theorem fits_holds (h : s.fits s' = true) (held : s.Holds W t w) : s'.Holds W t w := by
  unfold fits at h
  split at h
  · rename_i eq
    obtain ⟨width, parts⟩ := s'
    cases eq
    exact empty_holds (Nat.blt_eq.mp h)
  · rw [Bool.and_eq_true] at h
    have same := Nat.eq_of_beq_eq_true h.1
    unfold Holds
    rw [← same]
    exact ⟨held.1, fun j lt => Content.fits_holds (row_nth h.2 j) (held.2 j lt)⟩

/-- Some bits of a word. -/
theorem extract_gives (sound : t.Sound W.inputs) (h : c.Holds W t w) (small : lo < 64)
    (le : len ≤ 64) : Content.Gives W t (extract t c lo len) (part lo len w) := by
  unfold extract
  split
  · split
    · rename_i whole
      rw [Bool.and_eq_true] at whole
      obtain rfl := Nat.eq_of_beq_eq_true whole.1
      obtain rfl := Nat.eq_of_beq_eq_true whole.2
      exact .here sound (Content.ofOperand_holds h)
    · exact .here sound trivial
  refine (Content.apply_gives sound h (Content.const_holds lo)).next fun _ sound h => ?_
  have found := Content.apply_gives (op := .and) sound h (Content.const_holds (1 <<< len - 1))
  have value : Binary.and.apply (Binary.right.apply w (BitVec.ofNat 64 lo))
      (BitVec.ofNat 64 (1 <<< len - 1)) = part lo len w := by
    change (w >>> ((BitVec.ofNat 64 lo).toNat % 64)) &&& _ = _
    rw [part_mask le, Nat.shiftLeft_eq, one_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := lo) (by omega), Nat.mod_eq_of_lt small]
  rwa [value] at found

/-- Adjacent parts. -/
theorem gather_gives (sound : t.Sound W.inputs) (h : s.Holds W t w)
    (le : s.width * (i + n) + s.width ≤ 8) :
    Content.Gives W t (gather t s i n)
      (part (8 * (s.width * i)) (8 * s.width * (n + 1)) w) := by
  induction n with
  | zero =>
    have := h.2 i le
    rw [Nat.zero_add, Nat.mul_one]
    exact ⟨.refl, sound, this⟩
  | succ n ih =>
    have grow : s.width * (i + (n + 1)) = s.width * (i + n) + s.width := by ring
    have total : s.width * (i + (n + 1)) = s.width * i + s.width * (n + 1) := by ring
    unfold gather
    refine (ih (by omega)).next fun more sound low => ?_
    refine (Content.apply_gives sound ((h.2 _ le).later more)
      (Content.const_holds (8 * s.width * (n + 1)))).next fun more sound high => ?_
    have found := Content.apply_gives (op := .or) sound (low.later more) high
    have value : Binary.or.apply (part (8 * (s.width * i)) (8 * s.width * (n + 1)) w)
        (Binary.left.apply (part (8 * (s.width * (i + (n + 1)))) (8 * s.width) w)
          (BitVec.ofNat 64 (8 * s.width * (n + 1)))) =
        part (8 * (s.width * i)) (8 * s.width * (n + 1 + 1)) w := by
      have sum : 8 * s.width * (n + 1 + 1) = 8 * s.width * (n + 1) + 8 * s.width := by ring
      have place : 8 * (s.width * (i + (n + 1))) =
          8 * (s.width * i) + 8 * s.width * (n + 1) := by ring
      have bound : 8 * s.width * (n + 1) + 8 * s.width ≤ 64 := by
        have : 8 * s.width * (n + 1) = 8 * (s.width * (n + 1)) := by ring
        omega
      change part _ _ w ||| (part _ _ w) <<< ((BitVec.ofNat 64 (8 * s.width * (n + 1))).toNat %
        64) = _
      rw [sum, part_join bound, place, BitVec.toNat_ofNat]
      have := h.1
      rw [Nat.mod_eq_of_lt (a := 8 * s.width * (n + 1)) (b := 2 ^ 64) (by omega),
        Nat.mod_eq_of_lt (a := 8 * s.width * (n + 1)) (b := 64) (by omega)]
    rwa [value] at found

/-- The first half of a word. -/
theorem half_holds {width : Nat} (h : s.Holds W t w) (eq : half s k width = some c) :
    c.Holds W t (part (8 * k) (8 * width) w) := by
  unfold half at eq
  split at eq
  · rename_i sizes
    rw [Bool.and_eq_true, Bool.and_eq_true] at sizes
    have four := Nat.eq_of_beq_eq_true sizes.1
    obtain rfl := Nat.eq_of_beq_eq_true sizes.2.1
    obtain rfl := Nat.eq_of_beq_eq_true sizes.2.2
    split at eq
    · obtain ⟨x, known, rfl⟩ := Option.map_eq_some_iff.mp eq
      have held := h.2 0 (by omega)
      rw [four] at held
      have value := Content.operand_value known held
      change x.value _ = some (part 0 32 (part 0 64 w))
      rw [part_whole]
      exact value
    · contradiction
  · contradiction

/-- A load returns the described value. -/
theorem load_gives {width : Nat} (sound : t.Sound W.inputs) (h : s.Holds W t w)
    (le : k + width ≤ 8) (some_ : 0 < width) :
    Content.Gives W t (load t s k width) (part (8 * k) (8 * width) w) := by
  have pos := h.1
  unfold load
  split
  · rename_i same
    obtain rfl := Nat.eq_of_beq_eq_true same
    split
    · rename_i whole
      have whole := Nat.eq_of_beq_eq_true whole
      have at_ : s.width * (k / s.width) = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)
      have := h.2 (k / s.width) (by omega)
      rw [at_] at this
      exact ⟨.refl, sound, this⟩
    · exact ⟨.refl, sound, trivial⟩
  · have at_ := Nat.div_add_mod k s.width
    split
    · rename_i inside
      rw [Bool.and_eq_true] at inside
      have fit := Nat.ble_eq.mp inside.1
      have room := Nat.ble_eq.mp inside.2
      have found := extract_gives (lo := 8 * (k % s.width)) (len := 8 * width) sound
        (h.2 _ room) (by omega) (by omega)
      rwa [part_part (by omega) (by omega),
        show 8 * (s.width * (k / s.width)) + 8 * (k % s.width) = 8 * k by omega] at found
    · split
      · rename_i both
        rw [Bool.and_eq_true] at both
        have whole := Nat.eq_of_beq_eq_true both.1
        have size := Nat.eq_of_beq_eq_true both.2
        split
        · rename_i c eq
          exact ⟨.refl, sound, half_holds h eq⟩
        have found := gather_gives (i := k / s.width) (n := width / s.width - 1) sound h (by
          have : s.width * (k / s.width + (width / s.width - 1)) + s.width =
            s.width * (k / s.width) + s.width * (width / s.width - 1 + 1) := by ring
          omega)
        rwa [show 8 * (s.width * (k / s.width)) = 8 * k by omega,
          show 8 * s.width * (width / s.width - 1 + 1) = 8 * width by
            rw [Nat.mul_assoc, ← size]] at found
      · exact ⟨.refl, sound, trivial⟩

/-- The parts of a slot. -/
theorem divide_gives {width : Nat} (sound : t.Sound W.inputs) (h : s.Holds W t w)
    (le : width * n ≤ 8) (pos : 0 < width) :
    t.Extends W.calls W.inputs (divide t s width n).1 ∧ (divide t s width n).1.Sound W.inputs ∧
      (divide t s width n).2.length = n ∧ ∀ j < n, (nth .top j (divide t s width n).2).Holds W
        (divide t s width n).1 (part (8 * (width * j)) (8 * width) w) := by
  induction n with
  | zero => exact ⟨.refl, sound, rfl, fun j lt => by omega⟩
  | succ n ih =>
    have grow : width * (n + 1) = width * n + width := by ring
    obtain ⟨more, sound', size, parts⟩ := ih (by omega)
    have found := load_gives sound' (h.later more) (k := width * n) (width := width)
      (by omega) pos
    unfold divide Log.next
    generalize divide t s width n = r at more sound' size parts found ⊢
    obtain ⟨t1, ps⟩ := r
    dsimp only at more sound' size parts found ⊢
    generalize load t1 s (width * n) width = r at found ⊢
    obtain ⟨t2, c⟩ := r
    dsimp only
    rw [Content.force_eq]
    refine ⟨more.trans found.more, found.sound, ?_, fun j lt => ?_⟩
    · change (ps ++ [c]).length = n + 1
      rw [List.length_append, size]
      rfl
    · change (nth .top j (ps ++ [c])).Holds W t2 _
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · rw [nth_left (size ▸ lt)]
        exact (parts j lt).later found.more
      · rw [← size, nth_last, size]
        exact found.holds

private theorem update_holds {width q : Nat} {parts : List Content} {m : Memory} {x : Word}
    (pos : 0 < width) (le : width * q + width ≤ 8)
    (old : ∀ j, width * j + width ≤ 8 → (nth .top j parts).Holds W t
      (part (8 * (width * j)) (8 * width) (readLE m x 8)))
    (new : c.Holds W t (part 0 (8 * width) v)) :
    (⟨width, update c q parts⟩ : Slot).Holds W t
      (readLE (storeLE width m (x + BitVec.ofNat 64 (width * q)) v) x 8) := by
  refine ⟨pos, fun j lt => ?_⟩
  change (nth .top j (update c q parts)).Holds W t (part (8 * (width * j)) (8 * width) _)
  change width * j + width ≤ 8 at lt
  rcases nth_update .top c j q parts with ⟨eq, ne⟩ | ⟨rfl, eq | eq⟩
  · rw [eq, store_other le lt]
    · exact old j lt
    · rcases Nat.lt_or_gt_of_ne ne with less | more
      · have := Nat.mul_le_mul_left width (Nat.succ_le_of_lt less)
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left width (Nat.succ_le_of_lt more)
        rw [Nat.mul_succ] at this
        omega
  · rw [eq, store_same le]
    exact new
  · rw [eq]
    trivial

/-- A store leads to the described bytes. -/
theorem store_gives {width : Nat} {m : Memory} {x : Word} (sound : t.Sound W.inputs)
    (h : s.Holds W t (readLE m x 8)) (hc : c.Holds W t v) (le : k + width ≤ 8)
    (pos : 0 < width) : t.Extends W.calls W.inputs (store t s k width c).1 ∧
      (store t s k width c).1.Sound W.inputs ∧ (store t s k width c).2.Holds W
        (store t s k width c).1 (readLE (storeLE width m (x + BitVec.ofNat 64 k) v) x 8) := by
  unfold store
  split
  · rename_i all
    rw [Bool.and_eq_true] at all
    obtain rfl := Nat.eq_of_beq_eq_true all.1
    obtain rfl := Nat.eq_of_beq_eq_true all.2
    refine ⟨.refl, sound, whole_holds ?_⟩
    have := store_same (m := m) (x := x) (v := v) (k := 0) (n := 8) (by decide)
    change part 0 64 _ = part 0 64 v at this
    rw [part_whole, part_whole] at this
    rwa [this]
  · split
    · exact ⟨.refl, sound, empty_holds pos⟩
    · rename_i whole
      have at_ : width * (k / width) = k :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true whole))
      have low := Content.apply_gives (op := .and) sound hc
        (Content.const_holds (1 <<< (8 * width) - 1))
      have value : Binary.and.apply v (BitVec.ofNat 64 (1 <<< (8 * width) - 1)) =
          part 0 (8 * width) v := by
        rw [part_mask (by omega), Nat.shiftLeft_eq, one_mul, BitVec.ushiftRight_zero]
        rfl
      rw [value] at low
      unfold Log.next
      generalize c.apply t .and (.const (1 <<< (8 * width) - 1)) = r at low ⊢
      obtain ⟨t1, c'⟩ := r
      dsimp only
      split
      · rename_i same
        have same := Nat.eq_of_beq_eq_true same
        refine ⟨low.more, low.sound, ?_⟩
        have old := (h.later low.more).2
        rw [same] at old
        have found := update_holds (q := k / width) pos (by omega) old low.holds
        rwa [at_] at found
      · obtain ⟨more, sound', size, parts⟩ := divide_gives (n := 8 / width) low.sound
          (h.later low.more) (Nat.mul_div_le 8 width) pos
        generalize divide t1 s width (8 / width) = r at more sound' size parts ⊢
        obtain ⟨t2, ps⟩ := r
        dsimp only at more sound' size parts ⊢
        refine ⟨low.more.trans more, sound', ?_⟩
        have found := update_holds (q := k / width) pos (by omega) (parts := ps)
          (fun j lt => parts j (by
            rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le pos, Nat.mul_comm, Nat.mul_succ]
            exact lt)) (low.holds.later more)
        rwa [at_] at found

theorem extract_grows : t.Grows (extract t c lo len).1 := by
  unfold extract
  repeat' split
  all_goals first | exact .refl | exact .next Content.apply_grows Content.apply_grows

theorem gather_grows : t.Grows (gather t s i n).1 := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .next ih (.next Content.apply_grows Content.apply_grows)

/-- A load continues the log. -/
theorem load_grows {width : Nat} : t.Grows (load t s k width).1 := by
  unfold load
  repeat' split
  all_goals first | exact .refl | exact extract_grows | exact gather_grows

theorem divide_grows {width : Nat} : t.Grows (divide t s width n).1 := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine .next ih (.next load_grows ?_)
    rw [Content.force_eq]
    exact .refl

/-- A store continues the log. -/
theorem store_grows {width : Nat} : t.Grows (store t s k width c).1 := by
  unfold store
  split
  · exact .refl
  · split
    · exact .refl
    · refine .next Content.apply_grows ?_
      split
      · exact .refl
      · exact .next divide_grows .refl

end Slot

end BtcLean.Impl.ISA.Tape
