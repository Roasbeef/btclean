import BtcLean.Impl.ISA.HeapTrailApart
import BtcLean.Impl.ISA.X86.CheckSigOperand

/-!
  # A vector of bytes that a call only reads on x86-64

  The vector may lie in the frame of the caller. The callee needs to know
  only that its own ranges do not overlap it.

  Checked claims:
  * The vector is the same after every step that the callee may take.
  * For a call that uses only one of these ranges as its stack, the vector
    is an operand in ordinary memory.
  * An operand of a routine is such a vector for every callee on its stack.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The vector at `vec` holds `bytes` at `ptr`, is in use and does not
overlap the ranges `rs`. -/
structure BytesInput (p : Permissions) (H : Heap (Data p)) (m : Memory)
    (rs : List (Word × Nat)) (vec ptr : Word) (bytes : List UInt8) : Prop where
  /-- The first two fields can be read. -/
  read : UserSpan p.readable vec 16
  /-- They are in use. -/
  own : H.Owned m vec 16
  /-- They are not in the ranges. -/
  clear : ∀ r ∈ rs, Apart r (vec, 16)
  /-- The start of the contents. -/
  first : readLE m vec 8 = ptr
  /-- The end of the contents. -/
  last : readLE m (vec + 8#64) 8 = ptr + word bytes.length
  /-- The contents can be read. -/
  readData : UserSpan p.readable ptr bytes.length
  /-- They are in use. -/
  ownData : H.Owned m ptr bytes.length
  /-- They are not in the ranges. -/
  clearData : ∀ r ∈ rs, Apart r (ptr, bytes.length)
  /-- The contents. -/
  data : ShaReply.argument m ptr (word bytes.length) = bytes
  /-- The size is far below 2^31. -/
  small : bytes.length < 2 ^ 30

variable {p : Permissions} {H : Heap (Data p)} {m heap : Memory} {rs qs news : List (Word × Nat)}
  {vec ptr : Word} {bytes : List UInt8} {r : Word × Nat} {S : Word × Nat} {base : Memory}
  {mine : List (Word × Nat)} {k : Nat}

/-- A range in use stays apart from every block that is new since then. -/
private theorem laterClear (own : H.Owned m r.1 r.2) (clear : ∀ q ∈ rs, Apart q r)
    (trail : HeapTrail H rs m heap news) (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) :
    ∀ q ∈ qs, Apart q r := by
  intro q mem
  obtain ⟨b, mem', part⟩ := inside q mem
  rcases List.mem_append.mp mem' with mem' | mem'
  · exact (clear b mem').mono part
  · exact (trail.apart mem' own clear).mono part

/-- The same after further steps, for a callee's bound inside the present one. -/
theorem BytesInput.later (h : BytesInput p H m rs vec ptr bytes)
    (trail : HeapTrail H rs m heap news) (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) :
    BytesInput p H heap qs vec ptr bytes := by
  have gap : Clear rs vec 16 := Clear.apart (r := (vec, 16)) h.clear
  have gap' : Clear rs ptr bytes.length := Clear.apart (r := (ptr, bytes.length)) h.clearData
  have value : (word bytes.length).toNat = bytes.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact {
    read := h.read
    own := trail.keeps.owned h.own gap
    clear := laterClear (r := (vec, 16)) h.own h.clear trail inside
    first := (trail.keeps.read (h.own.head 8 (by decide))
      (by simpa using gap.field 0 8 (by decide))).trans h.first
    last := (trail.keeps.read (h.own.field 8 8 (by decide)) (gap.field 8 8 (by decide))).trans
      h.last
    readData := h.readData
    ownData := trail.keeps.owned h.ownData gap'
    clearData := laterClear (r := (ptr, bytes.length)) h.ownData h.clearData trail inside
    data := (trail.keeps.argument (value.symm ▸ h.ownData) (value.symm ▸ gap')).trans h.data
    small := h.small }

/-- The vector is still there. -/
theorem BytesInput.now (h : BytesInput p H m rs vec ptr bytes)
    (trail : HeapTrail H rs m heap news) : BytesInput p H heap rs vec ptr bytes :=
  h.later trail fun q mem => ⟨q, List.mem_append_left _ mem, .refl⟩

/-- It is an operand for a call that uses only the range `r` as its stack. -/
theorem BytesInput.operand (h : BytesInput p H m rs vec ptr bytes) (mem : r ∈ rs) :
    CheckSig.Operand p H r m vec ptr bytes :=
  ⟨h.read, h.own, h.clear r mem, h.first, h.last, h.readData, h.ownData, h.clearData r mem,
    h.data, h.small⟩

/-- An operand of a routine is apart from all ranges on its stack. -/
theorem CheckSig.Operand.input (h : CheckSig.Operand p H S base vec ptr bytes)
    (work : HeapWork H S base m mine k) (inside : ∀ r ∈ rs, Part r S) :
    BytesInput p H m rs vec ptr bytes :=
  ⟨h.read, fun i lt => work.old (h.own i lt), fun r mem => h.away.mono (inside r mem),
    h.begin work, h.finish work, h.readData, fun i lt => work.old (h.ownData i lt),
    fun r mem => h.awayData.mono (inside r mem), h.contents work, h.small⟩

end BtcLean.Impl.ISA.X86
