import BtcLean.Impl.Btcd.RiscV.Heap
import BtcLean.Impl.ISA.TokenizerTables
import BtcLean.Impl.ISA.RV64.Access

/-!
  # String arguments in the fork tokenizer

  A malformed push concatenates three literals with the opcode name.
  The record contains a pointer and length, so the record's own mapping
  alone cannot justify reading the name. The segment endpoints are the
  file-backed read-only PT_LOAD ranges in Verification/ISA/segments.tsv.

  Checked claims:
  * Every name in both tables has between 4 and 22 bytes and lies within
    its read-only load segment. A readable segment permits each such read.
  * Stores outside the records preserve all name ranges.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- The half-open file-backed read-only segment of the RV64 btcd fork. -/
def rvData : Nat × Nat := (0x450000, 0xa01430)

/-- The half-open file-backed read-only segment of the AMD64 btcd fork. -/
def amdData : Nat × Nat := (0x977000, 0xf499d0)

/-- A nonempty string fits in the linked data segment without wrapping. -/
def InData (segment : Nat × Nat) (ptr len : Word) : Prop :=
  segment.1 ≤ ptr.toNat ∧ 0 < len.toNat ∧ ptr.toNat + len.toNat ≤ segment.2

/-- A segment with an exclusive upper bound fits in the address space
and every byte of the segment has the stated permission. -/
def Permitted (permit : Word → Prop) (segment : Nat × Nat) : Prop :=
  segment.2 ≤ 2 ^ 64 ∧ ∀ a : Word, segment.1 ≤ a.toNat → a.toNat < segment.2 → permit a

/-- A string inside a permitted segment has a non-wrapping permitted span. -/
theorem InData.span {segment : Nat × Nat} {ptr len : Word} {permit : Word → Prop}
    (h : InData segment ptr len) (perm : Permitted permit segment) : Span permit ptr len.toNat := by
  obtain ⟨lo, _, hi⟩ := h
  have size := hi.trans perm.1
  refine ⟨size, fun i lt => perm.2 _ ?_ ?_⟩ <;>
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)] <;> omega

/-- The second and third words of each opcode record form a short name
inside the segment. -/
def Names (m : Memory) (base : Word) (segment : Nat × Nat) : Prop :=
  ∀ op : UInt8,
    let ptr := readLE m (record base op + 8) 8
    let len := readLE m (record base op + 16) 8
    InData segment ptr len ∧ 4 ≤ len.toNat ∧ len.toNat ≤ 22

/-- All name pointers and lengths survive any disjoint store. -/
theorem Names.after {m : Memory} {base a v : Word} {n : Nat} {segment : Nat × Nat}
    (live : Names m base segment) (apart : DisjointRead a n base (256 * 32)) :
    Names (storeLE n m a v) base segment := by
  intro op
  have bound := op.toNat_lt
  have offset : op.toBitVec.zeroExtend 64 * 32 = BitVec.ofNat 64 (op.toNat * 32) := by
    have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [BitVec.ofNat_mul, eq]
    rfl
  have field : DisjointRead a n (record base op) 32 := by
    rw [record, offset]
    exact apart.field _ _ (by omega)
  have ptr : DisjointRead a n (record base op + 8) 8 := field.field 8 8 (by decide)
  have len : DisjointRead a n (record base op + 16) 8 := field.field 16 8 (by decide)
  dsimp only
  rw [ptr.read_store, len.read_store]
  exact live op

private theorem names {m : Memory} {base : Word} {records : Array (BitVec 256)}
    {segment : Nat × Nat} (mapped : RecordsMapped base records m) (size : records.size = 256)
    (check : ∀ h l : Fin 16, let op := UInt8.ofNat (16 * h.val + l.val)
      let bits := records[op.toNat]!
      let ptr := (bits >>> 64).truncate 64
      let len := (bits >>> 128).truncate 64
      InData segment ptr len ∧ 4 ≤ len.toNat ∧ len.toNat ≤ 22) :
    Names m base segment := by
  intro op
  have bound := op.toNat_lt
  let h : Fin 16 := ⟨op.toNat / 16, by omega⟩
  let l : Fin 16 := ⟨op.toNat % 16, by omega⟩
  have combine : 16 * h.val + l.val = op.toNat := Nat.div_add_mod _ _
  have fields := check h l
  rw [combine, UInt8.ofNat_toNat] at fields
  dsimp only
  erw [mapped.read op size 8 (by decide), mapped.read op size 16 (by decide)]
  exact fields

/-- Every RV64 opcode name fits in the pinned read-only segment. -/
theorem names_rv64 {m : Memory}
    (mapped : RecordsMapped btcdRV64OpcodesBase btcdRV64Opcodes m) :
    Names m btcdRV64OpcodesBase rvData :=
  names mapped (by decide +kernel) (by unfold InData; decide +kernel)

/-- Every x86-64 opcode name fits in the pinned read-only segment. -/
theorem names_amd64 {m : Memory}
    (mapped : RecordsMapped btcdAMD64OpcodesBase btcdAMD64Opcodes m) :
    Names m btcdAMD64OpcodesBase amdData :=
  names mapped (by decide +kernel) (by unfold InData; decide +kernel)

end BtcLean.Impl.ISA.Tokenizer
