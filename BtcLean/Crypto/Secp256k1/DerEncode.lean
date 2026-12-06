import BtcLean.Crypto.Secp256k1.Der
/-!
  # Encoding ECDSA signatures in strict DER

  `Der.encode r s` is the strict DER encoding of an ECDSA signature, the
  form BIP66 requires and every signer produces: `0x30`, the total length,
  then `0x02 lenR r` and `0x02 lenS s`, each integer in its shortest
  two's-complement form. For a non-negative integer that is its minimal
  big-endian bytes (`minimalBytesOfNat`), with one `0x00` byte in front when
  the first byte has its sign bit set (`integerContent`); zero is the single
  byte `0x00`. Like the parsers in `Secp256k1.Der`, the encoder produces the
  DER bytes only: the sighash-type byte that follows on the stack is the
  script interpreter's to append.

  The theorems need only that `r` and `s` are below the group order `n`:
  then each integer has at most 33 content bytes, so the encoding has at most
  72 bytes and every length fits the one-byte short form. Zero values encode
  and parse back too; verification rejects them separately.

  Checked claims:
  - `natOfBytes_minimalBytesOfNat`, `natOfBytes_integerContent`: the content
    bytes read back as the number.
  - `minimalInteger_integerContent`: the content bytes satisfy BIP66's
    per-integer rules for every number.
  - `parseStrict_encode`, `isStrict_encode`: for `r` and `s` below `n` the
    encoding is strict DER and the strict parser returns `(r, s)`.
  - `parseLax_encode`: the lax parser also returns `(r, s)`.
-/

namespace BtcLean.Secp256k1.Der

/-- The minimal big-endian bytes of a number: no leading zero byte, and no
bytes at all for zero. -/
def minimalBytesOfNat (n : Nat) : List UInt8 :=
  if n = 0 then [] else minimalBytesOfNat (n / 256) ++ [UInt8.ofNat (n % 256)]
decreasing_by omega

/-- The content bytes of a non-negative DER integer: the minimal big-endian
bytes, preceded by `0x00` when the first byte has its sign bit set; zero is
`[0x00]`. -/
def integerContent (n : Nat) : List UInt8 :=
  match minimalBytesOfNat n with
  | [] => [0x00]
  | b :: rest => if 0x80 ≤ b.toNat then 0x00 :: b :: rest else b :: rest

/-- The strict DER encoding of the ECDSA signature `(r, s)`, without a
sighash-type byte: `0x30 total 0x02 lenR r 0x02 lenS s`. -/
def encode (r s : Nat) : List UInt8 :=
  let rBytes := integerContent r
  let sBytes := integerContent s
  0x30 :: UInt8.ofNat (rBytes.length + sBytes.length + 4) :: 0x02 :: UInt8.ofNat rBytes.length ::
    (rBytes ++ 0x02 :: UInt8.ofNat sBytes.length :: sBytes)

/-- The minimal bytes of zero are empty. -/
theorem minimalBytesOfNat_zero : minimalBytesOfNat 0 = [] := by
  rw [minimalBytesOfNat]; simp

/-- For a nonzero `n`, the minimal bytes of `n` are those of `n / 256`
followed by the byte `n % 256`. -/
theorem minimalBytesOfNat_of_ne_zero {n : Nat} (h : n ≠ 0) :
    minimalBytesOfNat n = minimalBytesOfNat (n / 256) ++ [UInt8.ofNat (n % 256)] := by
  rw [minimalBytesOfNat]; simp [h]

/-- Reading the minimal bytes of `n` big-endian returns `n`. -/
theorem natOfBytes_minimalBytesOfNat (n : Nat) : natOfBytes (minimalBytesOfNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; rw [minimalBytesOfNat_zero]; rfl
    · rw [minimalBytesOfNat_of_ne_zero h, natOfBytes_append_singleton, ih _ (by omega)]
      simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.dvd_refl, Nat.mod_mod_of_dvd]
      omega

/-- The minimal bytes of a number below `256 ^ k` number at most `k`. -/
theorem minimalBytesOfNat_length_le {n k : Nat} (h : n < 256 ^ k) :
    (minimalBytesOfNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using h
    simp [minimalBytesOfNat_zero]
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn, minimalBytesOfNat_zero]
    · rw [minimalBytesOfNat_of_ne_zero hn, List.length_append, List.length_singleton]
      have : n / 256 < 256 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ] using h
      have := ih this
      omega

/-- The minimal bytes of a nonzero number do not start with a zero byte. -/
theorem minimalBytesOfNat_head_ne_zero {n : Nat} {b : UInt8} {rest : List UInt8}
    (h : minimalBytesOfNat n = b :: rest) : b ≠ 0 := by
  intro hb
  subst hb
  have hval := natOfBytes_minimalBytesOfNat n
  have hn : n ≠ 0 := by
    rintro rfl
    simp [minimalBytesOfNat_zero] at h
  -- The value read from `0 :: rest` is below `256 ^ rest.length`, but a
  -- nonzero `n` has a byte string no longer than needed.
  rw [h, natOfBytes_cons] at hval
  have hlt := natOfBytes_lt rest
  simp only [UInt8.toNat_zero, Nat.zero_mul, Nat.zero_add] at hval
  have hlen := minimalBytesOfNat_length_le (n := n) (k := rest.length) (by omega)
  rw [h, List.length_cons] at hlen
  omega

/-- Reading the content bytes of a DER integer big-endian returns the
number. -/
theorem natOfBytes_integerContent (n : Nat) : natOfBytes (integerContent n) = n := by
  have hval := natOfBytes_minimalBytesOfNat n
  unfold integerContent
  split
  · rename_i hnil
    rw [hnil] at hval
    simpa [natOfBytes] using hval
  · rename_i b rest hcons
    rw [hcons] at hval
    split
    · rw [natOfBytes_cons]; simpa using hval
    · exact hval

/-- The content bytes of a number below `256 ^ 32` number at most 33. -/
theorem integerContent_length_le {n : Nat} (h : n < 256 ^ 32) :
    (integerContent n).length ≤ 33 := by
  have hlen := minimalBytesOfNat_length_le h
  unfold integerContent
  split
  · simp
  · rename_i b rest hcons
    rw [hcons] at hlen
    split <;> simp_all <;> omega

/-- The content bytes of every number satisfy BIP66's per-integer rules:
non-empty, sign bit clear, and no superfluous leading zero byte. -/
theorem minimalInteger_integerContent (n : Nat) : minimalInteger (integerContent n) = true := by
  unfold integerContent
  split
  · rfl
  · rename_i b rest hcons
    have hb := minimalBytesOfNat_head_ne_zero hcons
    have hb' : b.toNat ≠ 0 := fun h => hb (UInt8.toNat_inj.mp (by simpa using h))
    split
    · simp [minimalInteger]; omega
    · rename_i hlt
      cases rest <;> simp [minimalInteger] <;> omega

/-- For `r` and `s` below `n`, the strict framing of `encode r s` splits it
into the content bytes of `r` and of `s`. -/
theorem strictParts_encode {r s : Nat} (hr : r < groupOrder) (hs : s < groupOrder) :
    strictParts (encode r s) = some (integerContent r, integerContent s) := by
  have hn : groupOrder < 256 ^ 32 := by decide
  have hrl := integerContent_length_le (lt_trans hr hn)
  have hsl := integerContent_length_le (lt_trans hs hn)
  unfold encode
  generalize integerContent r = rb at hrl ⊢
  generalize integerContent s = sb at hsl ⊢
  have h1 : (UInt8.ofNat rb.length).toNat = rb.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h2 : (UInt8.ofNat sb.length).toNat = sb.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h3 : (UInt8.ofNat (rb.length + sb.length + 4)).toNat = rb.length + sb.length + 4 := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold strictParts
  simp only [h1, h2, h3, List.drop_left', List.take_left']
  simp
  omega

/-- For `r` and `s` below `n`, the strict parser reads `encode r s` as
`(r, s)`. -/
theorem parseStrict_encode {r s : Nat} (hr : r < groupOrder) (hs : s < groupOrder) :
    parseStrict (encode r s) = some (r, s) := by
  simp [parseStrict, strictParts_encode hr hs, minimalInteger_integerContent,
    natOfBytes_integerContent]

/-- For `r` and `s` below `n`, `encode r s` is strict DER (BIP66, sighash
byte excluded). -/
theorem isStrict_encode {r s : Nat} (hr : r < groupOrder) (hs : s < groupOrder) :
    isStrict (encode r s) = true := by
  rw [isStrict_iff_parseStrict_isSome, parseStrict_encode hr hs]
  rfl

/-- For `r` and `s` below `n`, the lax parser reads `encode r s` as
`(r, s)`. -/
theorem parseLax_encode {r s : Nat} (hr : r < groupOrder) (hs : s < groupOrder) :
    parseLax (encode r s) = some (r, s) := by
  rw [parseLax_eq_parseStrict (parseStrict_encode hr hs) hr hs, parseStrict_encode hr hs]

end BtcLean.Secp256k1.Der
