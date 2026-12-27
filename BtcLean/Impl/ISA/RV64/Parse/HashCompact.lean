import BtcLean.Impl.ISA.RV64.Parse.HashSink

/-!
  # The hash of a length in Core on RV64

  Checked claims:
  * `leads_writeCompact`: `WriteCompactSize` appends the CompactSize encoding to
    the message of the hasher.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h : Word} {m : Memory} {r : Nat → Word}
  {bytes : List UInt8} {n : Nat}

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> rv_side))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

/-- A small number is its value. -/
theorem word64 (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- The lowest byte of a number. -/
theorem short_store (n : Nat) : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 n >>> 0)) =
    (UInt8.ofNat n).toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The lower bytes of a number. -/
theorem low_store {k : Nat} (small : k ≤ 64) (n : Nat) :
    BitVec.setWidth 64 (BitVec.setWidth k (BitVec.ofNat 64 n >>> 0)) =
      (BitVec.ofNat k n).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 small)]

/-- A number of at most 252. -/
theorem compact_one (small : n < 253) :
    CompactSize.encode (UInt64.ofNat n) = [UInt8.ofNat n] := by
  have lt : UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, word64 (by omega)]
    exact small
  rw [CompactSize.encode, ite_eq_left lt]
  simp

/-- Two bytes. -/
theorem compact_two (large : 253 ≤ n) (small : n < 65536) :
    CompactSize.encode (UInt64.ofNat n) = 0xFD :: encodeBitVecLE 2 (BitVec.ofNat 16 n) := by
  have value : (UInt64.ofNat n).toNat = n := word64 (by omega)
  have ge : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, value]
    exact Nat.not_lt.mpr large
  have lt : UInt64.ofNat n < 2 ^ 16 := by
    rw [UInt64.lt_iff_toNat_lt, value]
    exact small
  rw [CompactSize.encode, ite_eq_right ge, ite_eq_left lt, CompactSize.encodeFixedWidth]
  congr 2
  exact BitVec.eq_of_toNat_eq (by simp)

/-- Four bytes. -/
theorem compact_four (large : 65536 ≤ n) (small : n < 2 ^ 32) :
    CompactSize.encode (UInt64.ofNat n) = 0xFE :: encodeBitVecLE 4 (BitVec.ofNat 32 n) := by
  have value : (UInt64.ofNat n).toNat = n := word64 (by omega)
  have ge : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, value]
    exact Nat.not_lt.mpr (Nat.le_trans (by decide) large)
  have ge' : ¬UInt64.ofNat n < 2 ^ 16 := by
    rw [UInt64.lt_iff_toNat_lt, value]
    exact Nat.not_lt.mpr large
  have lt : UInt64.ofNat n < 2 ^ 32 := by
    rw [UInt64.lt_iff_toNat_lt, value]
    exact small
  rw [CompactSize.encode, ite_eq_right ge, ite_eq_right ge', ite_eq_left lt,
    CompactSize.encodeFixedWidth]
  congr 2
  exact BitVec.eq_of_toNat_eq (by simp)

set_option maxRecDepth 65536 in
/-- `WriteCompactSize` for the hasher. The number is below 2 ^ 32. -/
theorem leads_writeCompact (env : HashEnv p lib cell m) (sink : HashSink p r (r 10) h 4160 m)
    (prior : Buffered m h bytes) (size : r 11 = BitVec.ofNat 64 n) (small : n < 2 ^ 32)
    (fits : bytes.length + 5 < 2 ^ 64) :
    Leads p lib ⟨coreRV64WriteCompactBase, r, m⟩ (Returned ⟨coreRV64WriteCompactBase, r, m⟩
      [(r 2 - 4160#64, 4160), (h, 104)] fun _ heap =>
        Buffered heap h (bytes ++ CompactSize.encode (UInt64.ofNat n))) := by
  have ⟨host, cover, hasher, lengths, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have code' := lengths .writeCompact
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun one => ?_) fun many => ?_
  · rv_run code'
    rv_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across prior (rs := [(r 2 - 64#64, 64)]) (by region) (by away))
      (text := spells_byte (x := UInt8.ofNat n) (by rv_fact; exact short_store _)) (n := 1)
      (length := rfl)
      (small := by omega) with q heap changes next
    obtain ⟨next, -⟩ := next
    have code' := lengths .writeCompact
    rv_run code'
    rv_run code'
    rv_return
    rw [compact_one (by omega)]
    exact next
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun two => ?_) fun big => ?_
  · rv_run code'
    rv_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across prior (rs := [(r 2 - 64#64, 64)]) (by region) (by away))
      (text := spells_byte (x := 0xFD) (by rv_fact; rfl)) (n := 1) (length := rfl)
      (small := by omega) with q heap changes next
    obtain ⟨next, -⟩ := next
    have code' := lengths .writeCompact
    rv_run code'
    rv_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across next (rs := [(r 2 - 64#64, 64)]) (by region) (by away))
      (text := spells_word (k := 2) (v := BitVec.ofNat 16 n) (by decide)
        (by rv_fact; exact low_store (by decide) n)) (n := 2)
      (length := encodeBitVecLE_length 2 _) (small := by simp; omega) with q heap changes next
    obtain ⟨next, -⟩ := next
    have code' := lengths .writeCompact
    rv_run code'
    rv_run code'
    rv_return
    rw [compact_two (by omega) two]
    simpa using next
  · rv_run code'
    rw [toNat_small (by omega)]
    refine leads_branch (fun no => absurd no (Nat.not_lt.mpr (Nat.le_trans
      (Nat.le_of_lt_succ small) (by decide)))) fun _ => ?_
    rv_run code'
    rv_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across prior (rs := [(r 2 - 64#64, 64)]) (by region) (by away))
      (text := spells_byte (x := 0xFE) (by rv_fact; rfl)) (n := 1) (length := rfl)
      (small := by omega) with q heap changes next
    obtain ⟨next, -⟩ := next
    have code' := lengths .writeCompact
    rv_run code'
    rv_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across next (rs := [(r 2 - 64#64, 64)]) (by region) (by away))
      (text := spells_word (k := 4) (v := BitVec.ofNat 32 n) (by decide)
        (by rv_fact; exact low_store (by decide) n)) (n := 4)
      (length := encodeBitVecLE_length 4 _) (small := by simp; omega) with q heap changes next
    obtain ⟨next, -⟩ := next
    have code' := lengths .writeCompact
    rv_run code'
    rv_run code'
    rv_return
    rw [compact_four (by omega) small]
    simpa using next

end BtcLean.Impl.ISA.RV64.Parse
