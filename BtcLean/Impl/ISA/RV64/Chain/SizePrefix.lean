import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Serialize.CompactSize

/-!
  # The size of a CompactSize prefix in Core on RV64

  Core measures a serialization with a stream that only counts. A stream
  object holds the address of the counter at offset 8. `WriteCompactSize`
  adds the length of the prefix of A1 to the counter.

  Checked claims:
  * `prefixSize_eq`: the four cases are the lengths of the specified encoding.
  * `leads_prefixSize`: the function adds this length and changes nothing
    else outside its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell counter : Word} {m : Memory} {r : Nat → Word}

/-- The number of bytes of a CompactSize prefix. -/
def prefixSize (n : Nat) : Nat :=
  if n < 253 then 1 else if n < 2 ^ 16 then 3 else if n < 2 ^ 32 then 5 else 9

/-- It is the length of the encoding. -/
theorem prefixSize_eq {n : Nat} (small : n < 2 ^ 64) :
    (CompactSize.encode (UInt64.ofNat n)).length = prefixSize n := by
  have value : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' small
  unfold CompactSize.encode prefixSize
  have test (k : Nat) (lt : k < 2 ^ 64) : UInt64.ofNat n < UInt64.ofNat k ↔ n < k := by
    rw [UInt64.lt_iff_toNat_lt, value, UInt64.toNat_ofNat_of_lt' lt]
  have one : UInt64.ofNat n < 253 ↔ n < 253 := test 253 (by decide)
  have two : UInt64.ofNat n < 2 ^ 16 ↔ n < 2 ^ 16 := by
    rw [show (2 ^ 16 : UInt64) = UInt64.ofNat (2 ^ 16) by decide, test _ (by decide)]
  have three : UInt64.ofNat n < 2 ^ 32 ↔ n < 2 ^ 32 := by
    rw [show (2 ^ 32 : UInt64) = UInt64.ofNat (2 ^ 32) by decide, test _ (by decide)]
  simp only [one, two, three]
  split_ifs <;> simp only [List.length_cons, CompactSize.encodeFixedWidth_length, List.length_nil]

set_option hygiene false in
/-- Store the sum and return. -/
local macro "count_back" : tactic => `(tactic|
  (repeat rv_run code' 34
   rv_return
   rw [read_eight]))

set_option maxRecDepth 65536 in
/-- `WriteCompactSize` on a counting stream. -/
theorem leads_prefixSize (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32))
    (stream : Shown p.readable 8 (r 10 + 8#64, 8)) (target : readLE m (r 10 + 8#64) 8 = counter)
    (count : Owned p.readable p.writable 8 (counter, 8))
    (gap : Apart (r 2 - 32#64, 32) (counter, 8)) :
    Leads p lib ⟨coreRV64CompactSizeLengthBase, r, m⟩
      (Returned ⟨coreRV64CompactSizeLengthBase, r, m⟩ [(counter, 8), (r 2 - 32#64, 32)]
        fun _ heap => readLE heap counter 8 =
          readLE m counter 8 + BitVec.ofNat 64 (prefixSize (r 11).toNat)) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .compactSizeLength
  rv_run code' 34
  refine leads_branch (fun large => ?_) fun small => ?_
  · rv_run code' 34
    refine leads_branch (fun more => ?_) fun less => ?_
    · rv_run code' 34
      rw [show 18446744073709551615#64 >>> 32 = 4294967295#64 by decide,
        show (4294967295#64).toNat = 4294967295 from rfl]
      refine leads_branch (fun huge => ?_) fun big => ?_
      · count_back
        rw [prefixSize, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · count_back
        rw [prefixSize, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · count_back
      rw [prefixSize, ite_eq_right (by omega), ite_eq_left (by omega)]
  · count_back
    rw [prefixSize, ite_eq_left (by omega)]

end BtcLean.Impl.ISA.RV64.Chain
