import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # The operands of an RV64 signature check

  The caller passes the signature and the key as std::vector objects. All
  of their bytes are in use when the check starts, and none is on the
  shared stack.

  Checked claims:
  * The fields and the contents keep their values during the check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The vector at `vec` holds `bytes` at `ptr`. -/
structure Operand (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (vec ptr : Word) (bytes : List UInt8) : Prop where
  /-- The first two fields can be read. -/
  read : Span p.readable vec 16
  /-- The vector is aligned. -/
  align : vec.toNat % 8 = 0
  /-- They are in use. -/
  own : H.Owned base vec 16
  /-- They are not on the stack. -/
  away : Apart S (vec, 16)
  /-- The start of the contents. -/
  first : readLE base vec 8 = ptr
  /-- The end of the contents. -/
  last : readLE base (vec + 8#64) 8 = ptr + word bytes.length
  /-- The contents can be read. -/
  readData : Span p.readable ptr bytes.length
  /-- They are in use. -/
  ownData : H.Owned base ptr bytes.length
  /-- They are not on the stack. -/
  awayData : Apart S (ptr, bytes.length)
  /-- The contents. -/
  data : ShaReply.argument base ptr (word bytes.length) = bytes
  /-- The size is far below 2^31. -/
  small : bytes.length < 2 ^ 30

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory}
  {vec ptr : Word} {bytes : List UInt8} {mine : List (Word × Nat)} {k : Nat}

/-- The start keeps its value. -/
theorem Operand.begin (h : Operand p H S base vec ptr bytes) (work : HeapWork H S base m mine k) :
    readLE m vec 8 = ptr :=
  (work.read (h.own.head 8 (by decide)) (h.away.heads le_rfl (by decide))).trans h.first

/-- The end keeps its value. -/
theorem Operand.finish (h : Operand p H S base vec ptr bytes)
    (work : HeapWork H S base m mine k) :
    readLE m (vec + 8#64) 8 = ptr + word bytes.length :=
  (work.read (h.own.field 8 8 (by decide)) (h.away.reads.field 8 8 (by norm_num))).trans h.last

/-- The contents keep their value. -/
theorem Operand.contents (h : Operand p H S base vec ptr bytes)
    (work : HeapWork H S base m mine k) :
    ShaReply.argument m ptr (word bytes.length) = bytes := by
  have value : (word bytes.length).toNat = bytes.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact (work.argument (value.symm ▸ h.ownData) (value.symm ▸ h.awayData.reads)).trans h.data

/-- The contents miss every range that a routine may change. -/
theorem Operand.apart (h : Operand p H S base vec ptr bytes) (work : HeapWork H S base m mine k)
    {r : Word × Nat} (inside : ∃ q ∈ S :: mine, Part r q) : Apart r (ptr, bytes.length) := by
  obtain ⟨q, mem, part⟩ := inside
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h.awayData.mono part
  · exact (work.foreign (r := (ptr, bytes.length)) h.ownData mem).mono part

end BtcLean.Impl.ISA.RV64.CoreSpend
