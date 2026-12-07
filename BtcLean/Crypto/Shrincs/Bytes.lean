import Mathlib.Tactic.Ring
/-!
  # SHRINCS byte-string and integer helpers

  The helper functions at the top of the SHRINCS reference
  (`impl/shrincs.py`): `ceildiv`, `replicate`, `zeros`, `concat`,
  Python slicing, and the big-endian `int.to_bytes` / `int.from_bytes`.

  Byte strings are `List UInt8`, the spec-layer convention of this
  repository, and every integer is a `Nat`, since the reference states that
  every quantity is a mathematical integer.

  One of these differs from Python in cases no SHRINCS call site reaches.
  Python's `n.to_bytes(len)` raises `OverflowError` when `n ≥ 256 ^ len`;
  `toBytesBE` keeps the low `len` bytes instead. The reference's `xor` is
  used only by `hmac_sha256`, which `BtcLean/Crypto/HmacSha256.lean` writes
  with `List.zipWith` directly, so it has no counterpart here.

  Checked claims:
  - `toBytesBE_length`: `toBytesBE len n` has exactly `len` bytes.
  - `fromBytesBE_toBytesBE`: decoding `toBytesBE len n` gives `n % 256 ^ len`.
  - `fromBytesBE_lt`: a string of `k` bytes decodes to a value below
    `256 ^ k`.
  - `toBytesBE_injective`: `toBytesBE len` is injective below `256 ^ len`.
  - `slice_length`: a slice of a long enough string has the requested length.
  - `slice_concat`: slicing the `i`-th block of a join of equal-length
    strings gives the `i`-th string.
-/

namespace BtcLean.Shrincs

/-- `ceildiv(a, b)` of the reference: `a` divided by `b`, rounded up. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `replicate(b, n)` of the reference: `n` copies of the byte `b`. -/
def replicate (b : UInt8) (n : Nat) : List UInt8 := List.replicate n b

/-- `zeros(n)` of the reference: `n` zero bytes. -/
def zeros (n : Nat) : List UInt8 := replicate 0 n

/-- `concat(array)` of the reference: the byte strings of a list, joined in
order. -/
def concat (array : List (List UInt8)) : List UInt8 := array.flatten

/-- Python's slice `x[a:b]` for `0 ≤ a`, `0 ≤ b`: the bytes at positions `a`
up to but excluding `b`, cut short at the end of `x`. -/
def slice (x : List UInt8) (a b : Nat) : List UInt8 := (x.drop a).take (b - a)

/-- Python's `n.to_bytes(len)`: the big-endian encoding of `n` in `len` bytes,
keeping the low `len` bytes when `n` does not fit. -/
def toBytesBE : (len : Nat) → (n : Nat) → List UInt8
  | 0, _ => []
  | len + 1, n => toBytesBE len (n / 256) ++ [UInt8.ofNat n]

/-- Python's `int.from_bytes(x)`: the big-endian value of a byte string. -/
def fromBytesBE (x : List UInt8) : Nat := x.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- `toBytesBE len n` has exactly `len` bytes. -/
@[simp] theorem toBytesBE_length (len n : Nat) : (toBytesBE len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [toBytesBE, ih]

/-- Folding the big-endian accumulator over a string with a starting value
`acc` adds `acc * 256 ^ length` to the string's own value. -/
theorem foldl_fromBytes (x : List UInt8) (acc : Nat) :
    x.foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ x.length + fromBytesBE x := by
  induction x generalizing acc with
  | nil => simp [fromBytesBE]
  | cons b x ih =>
    simp only [List.foldl_cons, fromBytesBE, List.length_cons] at *
    rw [ih, ih (0 * 256 + b.toNat)]
    ring

/-- Decoding `toBytesBE len n` gives `n` reduced modulo `256 ^ len`. -/
theorem fromBytesBE_toBytesBE (len n : Nat) : fromBytesBE (toBytesBE len n) = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [toBytesBE, fromBytesBE, Nat.mod_one]
  | succ len ih =>
    have h : fromBytesBE (toBytesBE len (n / 256) ++ [UInt8.ofNat n]) =
        fromBytesBE (toBytesBE len (n / 256)) * 256 + n % 256 := by
      simp [fromBytesBE, List.foldl_append]
    rw [toBytesBE, h, ih, Nat.pow_succ', Nat.mod_mul]
    ring

/-- A big-endian byte string encodes a value below `256 ^ length`. -/
theorem fromBytesBE_lt (x : List UInt8) : fromBytesBE x < 256 ^ x.length := by
  induction x with
  | nil => simp [fromBytesBE]
  | cons b x ih =>
    have h := foldl_fromBytes x (0 * 256 + b.toNat)
    simp only [fromBytesBE, List.foldl_cons] at h ⊢
    rw [h]
    have hb := b.toNat_lt
    simp only [fromBytesBE] at ih
    rw [List.length_cons, pow_succ', zero_mul, zero_add]
    have hb' : b.toNat + 1 ≤ 256 := by omega
    calc b.toNat * 256 ^ x.length + List.foldl (fun acc b => acc * 256 + b.toNat) 0 x
        < b.toNat * 256 ^ x.length + 256 ^ x.length := by omega
      _ = (b.toNat + 1) * 256 ^ x.length := by ring
      _ ≤ 256 * 256 ^ x.length := Nat.mul_le_mul_right _ hb'

/-- `toBytesBE len` is injective on the integers below `256 ^ len`. -/
theorem toBytesBE_injective {len n m : Nat} (hn : n < 256 ^ len) (hm : m < 256 ^ len)
    (h : toBytesBE len n = toBytesBE len m) : n = m := by
  have := congrArg fromBytesBE h
  rwa [fromBytesBE_toBytesBE, fromBytesBE_toBytesBE, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hm] at this

/-- A slice `x[a:b]` with `b ≤ x.length` has exactly `b - a` bytes (zero when
`b ≤ a`). -/
theorem slice_length {x : List UInt8} {a b : Nat} (h : b ≤ x.length) :
    (slice x a b).length = b - a := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- Joining strings that all have `n` bytes gives `n` bytes per string. -/
theorem concat_length_of_forall {L : List (List UInt8)} {n : Nat}
    (h : ∀ y ∈ L, y.length = n) : (concat L).length = L.length * n := by
  induction L with
  | nil => simp [concat]
  | cons a L ih =>
    simp only [concat, List.flatten_cons, List.length_append, List.length_cons] at *
    rw [h a (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring

/-- Slicing past a prefix of length `k` is slicing the rest at offsets
reduced by `k`. -/
theorem slice_append_right {a b : List UInt8} {k i j : Nat} (h : a.length = k) :
    slice (a ++ b) (k + i) (k + j) = slice b i j := by
  simp only [slice, ← List.drop_drop, List.drop_left' h]
  congr 1
  omega

/-- A slice that ends within the first string of an append is a slice of
that string. -/
theorem slice_append_left {a b : List UInt8} {i j : Nat} (h : j ≤ a.length) :
    slice (a ++ b) i j = slice a i j := by
  simp only [slice]
  by_cases hi : i ≤ a.length
  · rw [List.drop_append_of_le_length hi, List.take_append_of_le_length (by simp; omega)]
  · rw [show j - i = 0 by omega]
    simp

/-- Slicing a whole string from 0 to its length gives the string. -/
theorem slice_zero_length (a : List UInt8) : slice a 0 a.length = a := by simp [slice]

/-- A slice `[c:d]` of a slice `[a:b]`, with `d ≤ b - a`, is the slice
`[a + c : a + d]` of the original. -/
theorem slice_slice (x : List UInt8) {a b c d : Nat} (h : d ≤ b - a) :
    slice (slice x a b) c d = slice x (a + c) (a + d) := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- Joining strings of `n` bytes and slicing `[i * n : (i + 1) * n]` gives the
`i`-th string. -/
theorem slice_concat {L : List (List UInt8)} {n i : Nat}
    (h : ∀ y ∈ L, y.length = n) (hi : i < L.length) :
    slice (concat L) (i * n) ((i + 1) * n) = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    have ha : a.length = n := h a (by simp)
    cases i with
    | zero =>
      simp [slice, concat, ← ha]
    | succ i =>
      have := ih (fun y hy => h y (by simp [hy])) (by simpa using hi)
      simp only [concat, List.flatten_cons] at this ⊢
      rw [show (i + 1) * n = n + i * n by ring, show (i + 1 + 1) * n = n + (i + 1) * n by ring,
        slice_append_right ha]
      simpa using this
/-- If `x[a:b]` is `block`, then for `d ≤ b - a` the slice `x[a + c : a + d]` is
`block[c:d]`. -/
theorem slice_of_slice_eq {x block : List UInt8} {a b c d : Nat} (h : slice x a b = block)
    (hd : d ≤ b - a) : slice x (a + c) (a + d) = slice block c d := by
  rw [← h, slice_slice x hd]

/-- Slicing `a ++ b` from the end of `a` to the end of `b` gives `b`. -/
theorem slice_append_rest {a b : List UInt8} {k n : Nat} (ha : a.length = k)
    (hn : k + b.length = n) : slice (a ++ b) k n = b := by
  simp only [slice]
  rw [List.drop_left' ha, List.take_of_length_le (by omega)]

/-- Slicing `a ++ b` from 0 to the length of `a` gives `a`. -/
theorem slice_append_of_length {a b : List UInt8} {n : Nat} (h : a.length = n) :
    slice (a ++ b) 0 n = a := by
  subst h
  rw [slice_append_left le_rfl, slice_zero_length]

/-- When `a` has `k` bytes, the slice `[k : k + j]` of `a ++ b` is the first
`j` bytes of `b`. -/
theorem slice_append_at_length {a b : List UInt8} {k j : Nat} (h : a.length = k) :
    slice (a ++ b) k (k + j) = slice b 0 j := by
  simpa using slice_append_right (b := b) (i := 0) (j := j) h

/-- When `x` is `a ++ m ++ b` with `a` of length `i` and `m` of length `j - i`,
the slice `[i : j]` of `x` is `m`. -/
theorem slice_eq_of_eq_append {x a m b : List UInt8} {i j : Nat} (h : x = a ++ m ++ b)
    (ha : a.length = i) (hm : i + m.length = j) : slice x i j = m := by
  subst h
  rw [slice_append_left (by simp; omega), slice_append_rest ha hm]

end BtcLean.Shrincs
