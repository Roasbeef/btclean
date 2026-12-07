import Mathlib.Tactic.Ring
/-!
  # SHRINCS byte-string and integer helpers

  The helper functions at the top of the SHRINCS reference
  (`impl/shrincs.py`): `ceildiv`, `replicate`, `zeros`, `concat`, `xor`,
  Python slicing, and the big-endian `int.to_bytes` / `int.from_bytes`.

  Byte strings are `List UInt8`, the spec-layer convention of this
  repository, and every integer is a `Nat`, since the reference states that
  every quantity is a mathematical integer.

  Two of these differ from Python in the cases no SHRINCS call site reaches.
  Python's `n.to_bytes(len)` raises `OverflowError` when `n ≥ 256 ^ len`;
  `toBytesBE` keeps the low `len` bytes instead. Python's `xor` asserts equal
  lengths; `xorBytes` stops at the shorter operand.

  Checked claims:
  - `toBytesBE_length`: `toBytesBE len n` has exactly `len` bytes.
  - `fromBytesBE_toBytesBE`: decoding `toBytesBE len n` gives `n % 256 ^ len`.
  - `toBytesBE_injective`: `toBytesBE len` is injective below `256 ^ len`.
  - `slice_length`: a slice of a long enough string has the requested length.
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

/-- `xor(s1, s2)` of the reference: the bytewise XOR of two strings. The
reference requires equal lengths; this stops at the shorter one. -/
def xorBytes (s1 s2 : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) s1 s2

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

/-- `toBytesBE len` is injective on the integers below `256 ^ len`. -/
theorem toBytesBE_injective {len n m : Nat} (hn : n < 256 ^ len) (hm : m < 256 ^ len)
    (h : toBytesBE len n = toBytesBE len m) : n = m := by
  have := congrArg fromBytesBE h
  rwa [fromBytesBE_toBytesBE, fromBytesBE_toBytesBE, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hm] at this

/-- A slice `x[a:b]` with `a ≤ b ≤ x.length` has exactly `b - a` bytes. -/
theorem slice_length {x : List UInt8} {a b : Nat} (h : b ≤ x.length) :
    (slice x a b).length = b - a := by
  simp only [slice, List.length_take, List.length_drop]
  omega

end BtcLean.Shrincs
