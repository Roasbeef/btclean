import BtcLean.Impl.ISA.X86.GoKept
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # Rules for the blocks of a Go routine on x86-64

  A block is a checked path between two known places of a routine. Go clears a
  local record with 16-byte stores of XMM15, which holds zero.

  Checked claims:
  * Two blocks in a row are one checked path.
  * After a store of 16 zero bytes every field inside them is zero, and the
    other known words of the frame are unchanged.
-/

namespace BtcLean.Impl.ISA.X86

open Lean

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

/-- Two checked paths in a row. -/
theorem arrives_bind {p : Permissions} {s : State} {mid post : State → Prop}
    (h : CheckedArrives p s mid) (next : ∀ t, mid t → CheckedArrives p t post) :
    CheckedArrives p s post := by
  obtain ⟨first, t, path, ok⟩ := h
  obtain ⟨_, u, rest, done⟩ := next t ok
  exact ⟨first, u, path.trans rest, done⟩

/-- A checked path with a weaker conclusion. -/
theorem arrives_mono {p : Permissions} {s : State} {mid post : State → Prop}
    (h : CheckedArrives p s mid) (next : ∀ t, mid t → post t) : CheckedArrives p s post := by
  obtain ⟨first, t, path, ok⟩ := h
  exact ⟨first, t, path, next t ok⟩

/-- The low half of an address computation without an index. -/
theorem zero_add_word (x : Word) : 0 + x = x := BitVec.zero_add x

/-- An address without a displacement. -/
theorem add_zero_word (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The bytes `a` to `a + n` are zero, so the word there is zero. -/
theorem read_zero {m : Memory} {a : Word} {n : Nat} (zero : ∀ i, i < n → m (a + word i) = 0) :
    readLE m a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last : m (a + BitVec.ofNat 64 n) = 0 := zero n (Nat.lt_succ_self n)
    rw [readLE, ih fun i hi => zero i (by omega), last]
    simp

private theorem gone (m : Memory) (sp : Word) (off k : Nat) (lt : k < 16) :
    storeLE 8 (storeLE 8 m (sp + word off) 0) (sp + word (off + 8)) 0 (sp + word (off + k)) =
      0 := by
  have dist (a b : Nat) : sp + word (a + b) - (sp + word a) = word b := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]
  have small (b : Nat) (lt : b < 16) : (word b).toNat = b := Nat.mod_eq_of_lt (by omega)
  rw [storeLE]
  split
  · simp
  next high =>
    have low : k < 8 := by
      by_contra! big
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le big
      rw [← Nat.add_assoc, dist, small j (by omega)] at high
      omega
    rw [storeLE, dist, small k lt, ite_eq_left low]
    simp

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g pc base : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {r : Nat → Word} {f : Flags}
  {fs : Word} {code : Array (BitVec 8)} {post : State → Prop}

/-- The routine stores 16 zero bytes. The fields `zs` lie inside them. -/
theorem Kept.wipe (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off off' : Nat) (zs : List (Nat × Nat))
    (next : off' = off + 8) (avoid : Avoid l [(off, 16)] L.top) (fits : L.Fits off 16)
    (inner : ∀ z ∈ zs, off ≤ z.1 ∧ z.1 + z.2 ≤ off + 16)
    (run : ∀ q, Kept p H L sp g depth I start first (zs.map (fun z => (z.1, z.2, 0)) ++ l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) 16 ∧ CheckedArrives p ⟨pc, r, f,
      storeLE 8 (storeLE 8 m (sp + word off) 0) (sp + word off') 0, fs⟩ post := by
  subst next
  have top := fits.inside
  have zero : ∀ z ∈ zs, readLE (storeLE 8 (storeLE 8 m (sp + word off) 0) (sp + word (off + 8)) 0)
      (sp + word z.1) z.2 = 0 := fun z mem => read_zero fun i hi => by
    have inside := inner z mem
    obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_le (show off ≤ z.1 + i by omega)
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, eq]
    exact gone m sp off j (by omega)
  refine ⟨h.grant user off 16 (by omega), ?_⟩
  have kept : Kept p H L sp g depth I start first l cost
      (storeLE 8 (storeLE 8 m (sp + word off) 0) (sp + word (off + 8)) 0) := by
    have change : Changes [(sp + word off, 16)] m
        (storeLE 8 (storeLE 8 m (sp + word off) 0) (sp + word (off + 8)) 0) :=
      (Changes.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _).trans
        (.store (off := 8) (.head _) (by decide)
          (by rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]) _ _)
    exact h.wrote (k := 0) (rs := [(off, 16)]) change (Nat.zero_le _)
      (fun w mem => .inr ⟨_, .head _, by obtain rfl := List.mem_singleton.mp mem; exact .refl _⟩)
      avoid (by simpa using fits)
  have full : Kept p H L sp g depth I start first (zs.map (fun z => (z.1, z.2, 0)) ++ l) cost
      (storeLE 8 (storeLE 8 m (sp + word off) 0) (sp + word (off + 8)) 0) :=
    { kept with
      holds := fun q mem => by
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨z, inside, rfl⟩ := List.mem_map.mp mem
          exact zero z inside
        exact kept.holds q mem
      inside := fun q mem => by
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨z, inside, rfl⟩ := List.mem_map.mp mem
          have := inner z inside
          dsimp only
          omega
        exact kept.inside q mem }
  exact run _ full (text.now full.frame)

/-- The low half of a small word. -/
theorem half_word {n : Nat} (small : n < 2 ^ 32) : word n &&& 0xffffffff = word n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt small)

/-- A 32-bit move keeps a small word. -/
theorem move_word {n : Nat} (small : n < 2 ^ 32) :
    ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.truncate, BitVec.toNat_setWidth, word, BitVec.toNat_ofNat]
  omega

/-- The sign extension of a small word. -/
theorem sign_word {n : Nat} (small : n < 2 ^ 31) :
    ((word n).truncate 32).signExtend 64 = word n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), word_signed (by omega), word, BitVec.truncate,
    BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

/-- The jump below or equal is not taken for a larger word. -/
theorem above_words {a b : Nat} (lt : b < a) (small : a < 2 ^ 63) :
    ¬(decide ((word a).toNat < (word b).toNat) || word a == word b) = true := by
  have left : (word a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have right : (word b).toNat = b := Nat.mod_eq_of_lt (by omega)
  have other : word a ≠ word b := fun eq => by
    have value := congrArg BitVec.toNat eq
    rw [left, right] at value
    omega
  rw [left, right]
  simp [other]
  omega

/-- The jump above is not taken for a word that is not larger. -/
theorem not_above_words {a b : Nat} (le : a ≤ b) (small : b < 2 ^ 63) :
    ¬(!(decide ((word a).toNat < (word b).toNat) || word a == word b)) = true := by
  have left : (word a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have right : (word b).toNat = b := Nat.mod_eq_of_lt (by omega)
  rw [left, right]
  rcases le.eq_or_lt with rfl | lt
  · simp
  simp [lt]

/-- The jump above or equal is not taken for a smaller word. -/
theorem below_words {a b : Nat} (lt : a < b) (small : b < 2 ^ 63) :
    ¬(!decide ((word a).toNat < (word b).toNat)) = true := by
  have left : (word a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have right : (word b).toNat = b := Nat.mod_eq_of_lt (by omega)
  rw [left, right]
  simp [lt]

/-- The length without the last byte. -/
theorem word_pred {n : Nat} (some : 0 < n) : word n + -1 = word (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt some
  rw [word, word, Nat.zero_add, Nat.add_sub_cancel, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 k = w
  bv_decide

/-- An instruction that sets one byte from a condition keeps the other bytes
of the register. -/
theorem low_flag (x : Word) (c : Prop) [Decidable c] :
    (x &&& ~~~255 ||| if c then 1 else 0).truncate 8 = if c then 1 else 0 := by
  split_ifs <;> bv_decide

/-- Two sizes are equal if their words are. -/
theorem word_eq_iff {a b : Nat} (left : a < 2 ^ 63) (right : b < 2 ^ 63) :
    word a = word b ↔ a = b := by
  refine ⟨fun same => ?_, congrArg _⟩
  have value := congrArg BitVec.toNat same
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at value
  omega

/-- A Go bool as a word. -/
abbrev mark (b : Bool) : Word := if b then 1 else 0

/-- A stored bool reads back as it was stored. -/
theorem read_mark (b : Bool) (a : Word) (q : Memory) : readLE (storeLE 1 q a (mark b)) a 1 =
    mark b := by
  rw [readByte, storeLE]
  simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte, Nat.mul_zero]
  cases b <;> decide

/-- An 8-byte word reads back as it was stored. -/
theorem read_word (w : Word) (off : Nat) (q : Memory) :
    readLE (storeLE 8 q (sp + word off) w) (sp + word off) 8 = w := Scan.read_eight _ _ _

/-- A 4-byte word reads back as it was stored. -/
theorem read_half_word (v : BitVec 32) (a : Word) (q : Memory) :
    readLE (storeLE 4 q a (v.zeroExtend 64)) a 4 = v.zeroExtend 64 := by
  have off (i : Nat) (hi : i < 4) : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [readLE, storeLE, off 0 (by decide), off 1 (by decide), off 2 (by decide),
    off 3 (by decide), Nat.reduceLT, ↓reduceIte, Nat.reduceMul]
  bv_decide

/-- `known% h off k x` is the fact that a load of `k` bytes at the offset `off`
of the frame gives the known word `x`. -/
macro (name := knownWord) "known% " h:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Kept.holds $h ($off, $k, $x) (by field_mem))

/-- The low half of a 4-byte word. -/
theorem low_half (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by simp

/-- `go_store user code h text run off k x value` runs the block up to its next
store. The store writes the `k` bytes at the offset `off`, and `value` shows
that they read back as `x`. -/
macro (name := goStore) "go_store " user:ident code:ident h:ident text:ident run:ident off:num
    k:num x:term:max value:term:max : tactic =>
  `(tactic| (
    x86_block $text
    simp only [zero_add_word, add_zero_word, Runs.stack $run, BitVec.reduceAdd]
    refine Kept.put $user $h $code $off $k (x := $x) (of_decide_eq_true rfl) (by decide)
      (fun q => Eq.trans (read_word _ _ q) $value) fun _ $h $text => ?_))

/-- `go_put user code h text off k x value` continues after a store that
`go_step` has reached. The arguments are those of `go_store`. -/
macro (name := goPut) "go_put " user:ident code:ident h:ident text:ident off:num k:num
    x:term:max value:term:max : tactic =>
  `(tactic| (
    refine Kept.put $user $h $code $off $k (x := $x) (of_decide_eq_true rfl) (by decide)
      (fun q => Eq.trans (read_word _ _ q) $value) fun _ $h $text => ?_))

/-- `go_half user code h text off v` continues after a store of the 4-byte word
`v` that `go_step` has reached. -/
macro (name := goHalf) "go_half " user:ident code:ident h:ident text:ident off:num
    v:term:max : tactic =>
  `(tactic| (
    refine Kept.put $user $h $code $off 4 (x := ($v).zeroExtend 64) (of_decide_eq_true rfl)
      (by decide) (fun q => read_half_word $v _ q) fun _ $h $text => ?_))

/-- `go_flag user code h text run off b value` runs the block up to its next
store, which saves the bool `b` in one byte. -/
macro (name := goFlag) "go_flag " user:ident code:ident h:ident text:ident run:ident off:num
    b:term:max value:term:max : tactic =>
  `(tactic| (
    x86_block $text
    simp only [zero_add_word, add_zero_word, Runs.stack $run, BitVec.reduceAdd, $value:term]
    refine Kept.put $user $h $code $off 1 (x := mark $b) (of_decide_eq_true rfl) (by decide)
      (fun q => read_mark $b _ q) fun _ $h $text => ?_))

/-- `go_wipe user code h text run off next zs` runs the block up to its next
store of 16 zero bytes at the offset `off`. The fields `zs` become zero. -/
macro (name := goWipe) "go_wipe " user:ident code:ident h:ident text:ident run:ident off:num
    next:num zs:term:max : tactic =>
  `(tactic| (
    x86_block $text
    simp only [zero_add_word, add_zero_word, Runs.stack $run, Runs.low $run, Runs.high $run,
      BitVec.reduceAdd]
    refine Kept.wipe $user $h $code $off $next $zs rfl (of_decide_eq_true rfl) (by decide)
      (by decide) fun _ $h $text => ?_))

/-- `go_step text joins run [facts]` runs the code up to the next branch or
store, or up to one of the offsets `joins`. It replaces the words that the
routine loads. -/
macro (name := goStep) "go_step " text:ident joins:num* run:ident
    " [" facts:Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    x86_block $text $joins*
    try simp only [zero_add_word, add_zero_word, Runs.stack $run, BitVec.reduceAdd, $facts,*]))

/-- `go_forget h l` keeps only the known words `l`. -/
macro (name := goForget) "go_forget " h:ident l:term:max : tactic =>
  `(tactic| (
    have $h := Kept.forget (l' := $l) $h (by
      repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
      exact List.forall_mem_nil _)))

end BtcLean.Impl.ISA.X86
