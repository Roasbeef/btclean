import BtcLean.Impl.ISA.Core.StackItemsOwned

/-!
  # Fixed allocation pools for the Core interpreter

  Payload slots are indexed by insertion order. The header array
  moves to a separate interval whenever its capacity doubles.
  The temporary reader grows monotonically. Its first 520 sizes
  have individual slots. A final virtual interval covers larger
  requests in the reader's general allocation contract.

  Checked claims:
  * Pool access and separation give aligned, nonwrapping storage.
  * Every allocation in the heap can satisfy both data permissions.
  * A fresh payload fits before the next insertion's slot.
-/

namespace BtcLean.Impl.ISA.Core.SequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

/-- Both read and write permissions cover the virtual heap. Targets
may include stricter address validity checks in these predicates. -/
def Access (readable writable : Word → Prop) : Prop :=
  ∀ a : Word, 0x4000000 ≤ a.toNat → a.toNat < 0x90000000 → readable a ∧ writable a

/-- A 1,024-byte slot suffices for every Script payload at this index. -/
def payload (i : Nat) : Word := word (0x4000000 + 1024 * i)

/-- Doubling a nonzero capacity advances by more than 24 bytes per old slot. -/
def headers (count : Nat) : Word := word (0x4200000 + 32 * count)

/-- Each legal reader capacity has a separate slot. The zero capacity
denotes the initial null pointer. Larger ABI requests use a fallback. -/
def reader (n : Nat) : Word :=
  if n = 0 then 0 else if n ≤ 520 then word (0x4400000 + 1024 * n) else 0x10000000

/-- The original caller fits below the new allocation pools. -/
def Low (live : Word → Prop) : Prop := ∀ x : Word, live x → x.toNat < 0x4000000

/-- The caller and every occupied payload end before the next slot. -/
def Earlier (live : Word → Prop) (items : Items) : Prop :=
  ∀ x : Word, withItems live items x → x.toNat < 0x4000000 + 1024 * items.length

variable {readable writable : Word → Prop} {pointer : Word} {n d count : Nat}
  {live : Word → Prop} {items : Items}

/-- Any aligned, disjoint interval of the virtual pool gives a fresh allocation. -/
theorem space (access : Access readable writable)
    (lo : 0x4000000 ≤ pointer.toNat) (hi : pointer.toNat + n ≤ 0x90000000)
    (align : pointer.toNat % 16 = 0)
    (free : ∀ x : Word, pointer.toNat ≤ x.toNat → x.toNat < pointer.toNat + n → ¬live x) :
    Heap.Fresh live readable writable 0 0 pointer n := by
  have ok : RV64.Span (fun x => readable x ∧ writable x ∧ ¬live x) pointer n := by
    refine ⟨by omega, ?_⟩
    intro i hi'
    have idx : (pointer + BitVec.ofNat 64 i).toNat = pointer.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨read, write⟩ := access (pointer + BitVec.ofNat 64 i) (by omega) (by omega)
    exact ⟨read, write, free _ (by omega) (by omega)⟩
  refine ⟨⟨?_, ok.mono (fun _ h => h.1), ok.mono (fun _ h => h.2.2)⟩,
    ok.mono (fun _ h => h.2.1), align, by omega, fun _ h => by omega⟩
  intro eq
  rw [eq] at lo
  contradiction

/-- A byte in a nonwrapping region has the expected address bounds. -/
theorem region {x : Word} (fit : pointer.toNat + n ≤ 2 ^ 64)
    (offset : (x - pointer).toNat < n) :
    pointer.toNat ≤ x.toNat ∧ x.toNat < pointer.toNat + n := by
  rw [BitVec.toNat_sub] at offset
  omega

/-- Each supported payload slot has its expected natural address. -/
theorem payload_nat (small : d ≤ 1000) :
    (payload d).toNat = 0x4000000 + 1024 * d := by
  rw [payload, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Each header array has its expected natural address. -/
theorem headers_nat (bound : count ≤ 2000) :
    (headers count).toNat = 0x4200000 + 32 * count := by
  rw [headers, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A lower-address caller satisfies the empty-stack invariant. -/
theorem Low.empty (h : Low live) : Earlier live [] := by
  simpa [Low, Earlier, withItems] using h

/-- Installing a legal payload in its indexed slot keeps every earlier
byte and that payload below the next slot. -/
theorem Earlier.append {data : List UInt8} (h : Earlier live items)
    (small : items.length ≤ 1000) (size : data.length ≤ 520) :
    Earlier live (items ++ [(payload items.length, data)]) := by
  intro x held
  rw [List.length_append, List.length_singleton]
  suffices withItems live items x ∨ (x - payload items.length).toNat < data.length by
    rcases this with before | now
    · have := h x before
      omega
    have loc := payload_nat small
    have := region (by omega) now
    omega
  simpa only [withItems, List.mem_append, List.mem_singleton, or_and_right,
    exists_or, exists_eq_left, or_assoc] using held

end BtcLean.Impl.ISA.Core.SequencePool
