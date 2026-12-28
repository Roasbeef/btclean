import BtcLean.Impl.ISA.RV64.Chain.Hasher

/-!
  # The pieces of an output that Core hashes on RV64

  An output is its amount, the length of its script and the script. The length
  goes to the hasher with `WriteCompactSize`.

  Checked claims:
  * `spells_value`: a stored number of 64 bits is its encoding on the wire.
  * `leads_hasherCount`: the hasher gets the compact size of A1.
  * `signed_size`: how the size field of a script gives its length.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Sha (Buffered)
open CoreSha (Service Entry Back)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {a : Word}
  {bytes : List UInt8}

private theorem encoded_byte : ∀ {k : Nat} (v : BitVec (8 * k)) (i : Nat)
    (lt : i < (encodeBitVecLE k v).length),
    (encodeBitVecLE k v)[i].toBitVec = (v >>> (8 * i)).setWidth 8
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | k + 1, v, 0, _ => by simp [encodeBitVecLE]
  | k + 1, v, i + 1, lt => by
    have low : 8 * (i + 1) + 8 ≤ 8 * (k + 1) := by
      rw [encodeBitVecLE_length] at lt
      omega
    simp only [encodeBitVecLE, List.getElem_cons_succ]
    rw [encoded_byte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
      show 8 * i + j < 8 * k by omega, show 8 + (8 * i + j) = 8 * (i + 1) + j by omega]

/-- A stored number of 64 bits is its encoding on the wire. -/
theorem spells_value {x : UInt64} (h : readLE m a 8 = x.toBitVec) :
    Spells a (Codec.encode x) m := fun i lt => by
  have size : (Codec.encode x).length = 8 := encodeBitVecLE_length 8 _
  have byte := encoded_byte (k := 8) x.toBitVec i lt
  refine Eq.trans ?_ byte.symm
  rw [size] at lt
  rw [← readLE_byte m a (by decide) lt, h]

/-- `WriteCompactSize` gives the hasher the compact size of A1. -/
theorem leads_hasherCount (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r) (prior : Buffered m (r 10) bytes)
    {n : Nat} (size : r 11 = BitVec.ofNat 64 n)
    (small : bytes.length + (CompactSize.encode (UInt64.ofNat n)).length < 2 ^ 64) :
    Leads p lib ⟨Service.count.base, r, m⟩ (Returned ⟨Service.count.base, r, m⟩
      [(r 2 - 4096#64, 4096), (r 10, 104)] fun _ heap =>
        Buffered heap (r 10) (bytes ++ CompactSize.encode (UInt64.ofNat n))) := by
  obtain ⟨link, stack, object, gap⟩ := site
  have entry : Entry p ⟨Service.count.base, r, m⟩ .count := by
    refine ⟨rfl, code .count, ?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.count.base, r, m⟩ ⟨.count, entry,
    object.aligned, object.read, object.write, gap.reads⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, absorbed⟩ := all .count rfl
  refine ⟨back, changes, ?_⟩
  have same : UInt64.ofBitVec (r 11) = UInt64.ofNat n := by rw [size]; rfl
  rw [← same] at small ⊢
  exact absorbed bytes prior small

/-- The size field of a script gives its length. For contents outside the object
it has 29 more than the length. The code reads it as a signed number. -/
theorem signed_size {n : Nat} (small : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n ∧
      28 < ((BitVec.ofNat 32 (n + 29)).signExtend 64).toNat ∧
        ((BitVec.ofNat 32 (n + 29)).signExtend 64).setWidth 32 - 29#32 = BitVec.ofNat 32 n := by
  have low : (BitVec.ofNat 32 (n + 29)).toNat = n + 29 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [decide_eq_false (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  · rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, low]
    omega
  · have back (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by bv_decide
    rw [back, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- The two shifts keep the low half of a register. -/
theorem low_half_of_narrow {v : Word} {n : Nat} (h : v.setWidth 32 = BitVec.ofNat 32 n)
    (small : n < 2 ^ 32) : (v <<< 32) >>> 32 = BitVec.ofNat 64 n := by
  have low : v.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Two different offsets of less than a word give different addresses. -/
theorem offsets_apart {i j : Nat} (ne : i ≠ j) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro same
  have h : a + BitVec.ofNat 64 i - a = a + BitVec.ofNat 64 j - a := by rw [same]
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.add_comm a, BitVec.add_sub_cancel] at h
  have := congrArg BitVec.toNat h
  rw [toNat_small hi, toNat_small hj] at this
  exact ne this

end BtcLean.Impl.ISA.RV64.Chain
