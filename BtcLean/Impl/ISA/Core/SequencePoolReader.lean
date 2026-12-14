import BtcLean.Impl.ISA.Core.SequencePoolLayout

/-!
  # Reader allocations across a sequence of Core pushes

  The linked reader requires a response for every larger size below
  the signed 32-bit limit. On the checked Script path only a legal
  payload can become the prior capacity. This permits one additional
  virtual interval for every size above the Script limit.

  Checked claims:
  * Later buffers do not overlap the old one.
  * A reader allocation protects every occupied payload and the
    entire stack array, including spare slots.
-/

namespace BtcLean.Impl.ISA.Core.SequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open StackItems (withRegion)

variable {readable writable : Word → Prop}
variable {n d count cap : Nat} {live : Word → Prop} {items : Items} {x : Word}

/-- A nonempty legal buffer starts at its capacity-indexed slot. -/
theorem reader_nat (positive : 0 < cap) (small : cap ≤ 520) :
    (reader cap).toNat = 0x4400000 + 1024 * cap := by
  rw [reader, ite_eq_right positive.ne', ite_eq_left small, word,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A byte of a legal live reader lies inside the temporary storage pool. -/
theorem in_reader (small : cap ≤ 520) (member : (x - reader cap).toNat < cap) :
    0x4400000 ≤ x.toNat ∧ x.toNat < 0x4500000 := by
  have loc := reader_nat (by omega) small
  have := region (by omega) member
  omega

/-- Every byte in a supported header array is above the payload
slots and below the temporary storage. -/
theorem in_headers (bound : count ≤ 2000) (member : (x - headers count).toNat < 24 * count) :
    0x4200000 ≤ x.toNat ∧ x.toNat < 0x4400000 := by
  have loc := headers_nat bound
  have := region (by omega) member
  omega

/-- The caller, all occupied payloads and the array stay below the reader pool. -/
theorem Earlier.belowReader (h : Earlier live items)
    (small : items.length ≤ 1000) (bound : count ≤ 2000) :
    ∀ a : Word, withRegion (withItems live items) (headers count) (24 * count) a →
      a.toNat < 0x4400000 := by
  rintro a (old | header)
  · have := h a old
    omega
  exact (in_headers bound header).2

/-- The requested size determines a complete aligned interval in the
heap after the previous buffer. This includes the large fallback. -/
theorem reader_region (small : cap ≤ 520) (grow : cap < n) (bound : n < 2 ^ 31) :
    0x4400000 ≤ (reader n).toNat ∧ (reader n).toNat + n ≤ 0x90000000 ∧
    (reader n).toNat % 16 = 0 ∧ (reader cap).toNat + cap ≤ (reader n).toNat := by
  have prev : (reader cap).toNat ≤ 0x4400000 + 1024 * cap := by
    by_cases zero : cap = 0
    · subst cap
      decide
    exact (reader_nat (by omega) small).le
  by_cases legal : n ≤ 520
  · rw [reader_nat (by omega) legal]
    omega
  have large : reader n = 0x10000000 := by
    rw [reader, ite_eq_right (by omega), ite_eq_right legal]
  rw [large]
  change 0x4400000 ≤ 0x10000000 ∧ 0x10000000 + n ≤ 0x90000000 ∧
    0x10000000 % 16 = 0 ∧ (reader cap).toNat + cap ≤ 0x10000000
  omega

/-- A larger request below 2^31 has fresh backing storage disjoint
from the legal prior buffer and all live caller data. -/
theorem reader_fresh (access : Access readable writable)
    (keep : ∀ a : Word, live a → a.toNat < 0x4400000)
    (small : cap ≤ 520) (grow : cap < n) (bound : n < 2 ^ 31) :
    Heap.Fresh live readable writable (reader cap) cap (reader n) n := by
  obtain ⟨lo, hi, align, prior⟩ := reader_region small grow bound
  have fresh := space (live := live) access (by omega) hi align
    (fun a lb _ held => by have := keep a held; omega)
  refine ⟨fresh.1, fresh.2.1, align, by omega, ?_⟩
  intro i hi'
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (reader cap).toNat + i < 2 ^ 64)]
  omega

end BtcLean.Impl.ISA.Core.SequencePool
