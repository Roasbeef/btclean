import BtcLean.Crypto.Sha256

/-!
  # SHA-256 over whole blocks

  Checked claims:
  * Folding the whole blocks of a message ignores a short final fragment.
  * Folding can resume at a block boundary without revisiting earlier bytes.
  * Padding and folding gives the original SHA-256 state.
-/

namespace BtcLean.Sha256

private theorem forSize (n : Nat) : ([:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

private theorem foldPush {α β : Type} (xs : List α) (f : α → β) (a : Array β) :
    xs.foldl (fun arr i => arr.push (f i)) a = a ++ (xs.map f).toArray := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    apply Array.toList_inj.mp
    simp

private def wordAt (bytes : Array UInt8) (i : Nat) : UInt32 :=
  beWord bytes[4 * i]! bytes[4 * i + 1]! bytes[4 * i + 2]! bytes[4 * i + 3]!

private theorem toWords_eq (a : Array UInt8) :
    toWords a = ((List.range (a.size / 4)).map (wordAt a)).toArray := by
  simp only [toWords, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_bind, Id.run_pure, Array.mkEmpty_eq, forSize, ← List.range_eq_range']
  exact (foldPush _ (wordAt a) #[]).trans (by simp)

private theorem words_size (msg : List UInt8) :
    (toWords msg.toArray).size = msg.length / 4 := by
  simp [toWords_eq]

private theorem words_at (msg : List UInt8) (i : Nat) (hi : i < msg.length / 4) :
    (toWords msg.toArray)[i]! = wordAt msg.toArray i := by
  rw [toWords_eq, getElem!_pos _ _ (by simpa using hi)]
  simp

private def packet (msg : List UInt8) (b : Nat) : Array UInt32 :=
  (List.range 16).foldl
    (fun a j => a.set! j (toWords msg.toArray)[16 * b + j]!) (Array.replicate 16 0)

/-- Compress each complete 64-byte block starting at the supplied hash state. -/
def absorb (state : Array UInt32) (msg : List UInt8) : Array UInt32 :=
  (List.range (msg.length / 64)).foldl (fun s b => compress s (packet msg b)) state

/-- The whole-message implementation folds the padded message from the initial state. -/
theorem sha256State_eq_absorb (msg : List UInt8) :
    sha256State msg = absorb initialHash (pad msg) := by
  simp only [sha256State, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_pure, pure_bind, forSize, ← List.range_eq_range', words_size, Nat.div_div_eq_div_mul]
  rfl

private theorem fold_eq {α : Type} (f g : α → Nat → α) (st : α) (xs : List Nat)
    (eq : ∀ i ∈ xs, ∀ a, f a i = g a i) : xs.foldl f st = xs.foldl g st := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, eq x (by simp)]
    exact ih _ fun i hi => eq _ (List.mem_cons_of_mem _ hi)

private theorem byte_at (msg : List UInt8) (i : Nat) (hi : i < msg.length) :
    msg.toArray[i]! = msg[i] := by
  rw [getElem!_pos _ _ (by simpa)]
  simp

private theorem packet_eq (xs ys : List UInt8) (b c : Nat)
    (hx : b < xs.length / 64) (hy : c < ys.length / 64)
    (same : ∀ j : Nat, j < 64 → xs[64 * b + j]! = ys[64 * c + j]!) :
    packet xs b = packet ys c := by
  unfold packet
  apply fold_eq
  intro i hi a
  rw [List.mem_range] at hi
  rw [words_at _ _ (by omega), words_at _ _ (by omega)]
  apply congrArg (fun v => a.set! i v)
  have lane (k : Nat) (limit : k < 4) :
      xs.toArray[4 * (16 * b + i) + k]! = ys.toArray[4 * (16 * c + i) + k]! := by
    have h := same (4 * i + k) (by omega)
    rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at h
    rw [show 4 * (16 * b + i) + k = 64 * b + (4 * i + k) by omega,
      show 4 * (16 * c + i) + k = 64 * c + (4 * i + k) by omega, byte_at _ _ (by omega),
      byte_at _ _ (by omega)]
    exact h
  have first := lane 0 (by decide)
  simp only [Nat.add_zero] at first
  unfold wordAt
  rw [first, lane 1 (by decide), lane 2 (by decide), lane 3 (by decide)]

/-- Folding an aligned prefix and then the suffix gives the same state as folding both together. -/
theorem absorb_append (state : Array UInt32) (xs ys : List UInt8) (aligned : xs.length % 64 = 0) :
    absorb state (xs ++ ys) = absorb (absorb state xs) ys := by
  unfold absorb
  rw [List.length_append, show (xs.length + ys.length) / 64 =
    xs.length / 64 + ys.length / 64 by omega, List.range_add, List.foldl_append, List.foldl_map]
  have left (b : Nat) (hb : b < xs.length / 64) : packet (xs ++ ys) b = packet xs b := by
    apply packet_eq _ _ _ _ (by rw [List.length_append]; omega) hb
    intro i hi
    rw [getElem!_pos _ _ (by rw [List.length_append]; omega), getElem!_pos _ _ (by omega),
      List.getElem_append_left (by omega)]
  rw [fold_eq (fun s b => compress s (packet (xs ++ ys) b))
    (fun s b => compress s (packet xs b)) state (List.range (xs.length / 64))
    (fun i hi a => congrArg (compress a) (left i (List.mem_range.mp hi)))]
  apply fold_eq
  intro i hi a
  rw [List.mem_range] at hi
  apply congrArg (compress a)
  apply packet_eq _ _ _ _ (by rw [List.length_append]; omega) hi
  intro j hj
  rw [getElem!_pos _ _ (by rw [List.length_append]; omega), getElem!_pos _ _ (by omega),
    List.getElem_append_right (by omega)]
  congr 1
  omega

/-- A fragment shorter than a block leaves the input state intact. -/
theorem absorb_short (state : Array UInt32) (xs : List UInt8) (short : xs.length < 64) :
    absorb state xs = state := by
  unfold absorb
  rw [Nat.div_eq_of_lt short]
  rfl

/-- Every complete block preserves the eight-word state length. -/
theorem absorb_size (state : Array UInt32) (msg : List UInt8) (size : state.size = 8) :
    (absorb state msg).size = 8 := by
  unfold absorb
  induction List.range (msg.length / 64) generalizing state with
  | nil => exact size
  | cons _ _ ih => exact ih _ rfl

end BtcLean.Sha256
