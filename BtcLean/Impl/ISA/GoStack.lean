import BtcLean.Impl.ISA.GoHeap

/-!
  # The stack area of one routine and of its callees

  A routine owns its frame, and its callees use the stack below it. A caller
  proves once that this whole area is available and that its inputs lie
  outside it. This module derives the same facts for each callee.

  Checked claims:
  * The area of a callee lies inside the area of its caller.
  * Everything that the caller owns or reads has the same status for the
    callee.
  * A step that spares the bytes outside the area keeps all inputs, and steps
    compose.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A stack area around the base of a frame. -/
structure StackArea where
  /-- The base of the frame. -/
  sp : Word
  /-- The number of bytes below the base that callees may use. -/
  depth : Nat
  /-- The number of bytes from the base that the routine may use. This covers
  the frame and the argument slots. -/
  top : Nat

namespace StackArea

/-- A byte outside the area. -/
def Off (a : StackArea) (x : Word) : Prop :=
  a.depth + a.top ≤ (x - (a.sp - word a.depth)).toNat

/-- The area of a callee whose frame base lies `k` bytes lower. -/
def callee (a : StackArea) (k depth top : Nat) : StackArea := ⟨a.sp - word k, depth, top⟩

/-- The facts about an area that do not depend on the memory. -/
structure Held (p : Permissions) (H : GoHeap) (a : StackArea) : Prop where
  /-- The area stays inside the goroutine's stack. -/
  deep : H.floor + a.depth ≤ a.sp.toNat
  /-- It can be written. -/
  write : Span p.writable (a.sp - word a.depth) (a.depth + a.top)
  /-- It can be read. -/
  read : Span p.readable (a.sp - word a.depth) (a.depth + a.top)
  /-- The runtime's records lie elsewhere. -/
  records : ∀ x, H.records x → a.Off x

/-- What the runtime knows about the area. -/
structure Used (H : GoHeap) (a : StackArea) (m : Memory) : Prop where
  /-- The frame and the argument slots are in use, and a runtime call leaves
  them alone. -/
  area : Span (H.Safe a.sp m) a.sp a.top
  /-- The whole stack counts as in use. -/
  whole : ∀ x : Word, H.floor ≤ x.toNat → x.toNat < a.sp.toNat → H.live m x

/-- A byte that the routine reads, or must leave alone. -/
structure Input (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (x : Word) :
    Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It lies outside the area. -/
  away : a.Off x
  /-- A runtime call leaves it alone. -/
  safe : H.Safe a.sp m x

/-- What a step of the routine may do to the memory. -/
structure Step (H : GoHeap) (a : StackArea) (spent : Nat) (m heap : Memory) : Prop where
  /-- It may take from the heap. -/
  grown : H.Grown spent m heap
  /-- Safe bytes outside the area stay the same. -/
  kept : ∀ x, H.Safe a.sp m x → a.Off x → heap x = m x

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m heap out : Memory} {x b : Word}
  {k d n off spent more : Nat}

/-- A lower frame base as a number. -/
theorem below_nat {sp : Word} (fits : k ≤ sp.toNat) : (sp - word k).toNat = sp.toNat - k := by
  have bound := sp.isLt
  rw [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A range of the area that starts below the frame. -/
theorem Held.low {P : Word → Prop} (held : Held p H a)
    (area : Span P (a.sp - word a.depth) (a.depth + a.top)) (deep : k ≤ a.depth)
    (fits : n ≤ k + a.top) : Span P (a.sp - word k) n := by
  have inner := area.field (a.depth - k) n (by omega)
  have low := held.deep
  have bound := a.sp.isLt
  convert inner using 1
  apply BitVec.eq_of_toNat_eq
  rw [below_nat (by omega), BitVec.toNat_add, below_nat (by omega), BitVec.toNat_ofNat]
  omega

/-- The frame and the argument slots. -/
theorem Held.base {P : Word → Prop} (held : Held p H a)
    (area : Span P (a.sp - word a.depth) (a.depth + a.top)) : Span P a.sp a.top := by
  simpa [word] using held.low (k := 0) (n := a.top) area (Nat.zero_le _) (by omega)

/-- A range of the frame and the argument slots. -/
theorem Held.high {P : Word → Prop} (held : Held p H a)
    (area : Span P (a.sp - word a.depth) (a.depth + a.top)) (fits : off + n ≤ a.top) :
    Span P (a.sp + word off) n := (held.base area).field off n fits

/-- A byte outside the area avoids a range that starts below the frame. -/
theorem Held.off_low (held : Held p H a) (away : a.Off x) (deep : k ≤ a.depth)
    (fits : n ≤ k + a.top) : n ≤ (x - (a.sp - word k)).toNat := by
  have low := held.deep
  have bound := a.sp.isLt
  have place := x.isLt
  unfold Off at away
  rw [BitVec.toNat_sub, below_nat (by omega)] at away ⊢
  omega

/-- It avoids every range of the frame and the argument slots. -/
theorem Held.off_high (held : Held p H a) (away : a.Off x) (fits : off + n ≤ a.top) :
    n ≤ (x - (a.sp + word off)).toNat := by
  have low := held.deep
  have bound := a.sp.isLt
  have place := x.isLt
  have span := held.write.1
  unfold Off at away
  rw [BitVec.toNat_sub, below_nat (by omega)] at away
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- It avoids every range that starts at the frame base. -/
theorem Held.off_base (held : Held p H a) (away : a.Off x) (fits : n ≤ a.top) :
    n ≤ (x - a.sp).toNat := by
  have low := held.off_low (k := 0) (n := n) away (Nat.zero_le _) (by omega)
  rwa [show a.sp - word 0 = a.sp from BitVec.sub_zero _] at low

/-- The area of a callee is available. -/
theorem Held.callee (held : Held p H a) (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) :
    Held p H (a.callee k d n) := by
  have low := held.deep
  have base : a.sp - word k - word d = a.sp - word (k + d) := by
    rw [BitVec.sub_sub, word, word, word, ← BitVec.ofNat_add]
  have part {P : Word → Prop} (h : Span P (a.sp - word a.depth) (a.depth + a.top)) :
      Span P (a.sp - word k - word d) (d + n) := by
    rw [base]
    exact held.low h deep (by omega)
  refine ⟨?_, part held.write, part held.read, fun x mine => ?_⟩
  · change H.floor + d ≤ (a.sp - word k).toNat
    rw [below_nat (by omega)]
    omega
  change d + n ≤ (x - (a.sp - word k - word d)).toNat
  rw [base]
  exact held.off_low (held.records x mine) deep (by omega)

/-- A byte outside the caller's area is outside the callee's. -/
theorem Held.off_callee (held : Held p H a) (away : a.Off x) (deep : k + d ≤ a.depth)
    (fits : n ≤ k + a.top) : (a.callee k d n).Off x := by
  change d + n ≤ (x - (a.sp - word k - word d)).toNat
  rw [BitVec.sub_sub, word, word, ← BitVec.ofNat_add]
  exact held.off_low away deep (by omega)

/-- The runtime knows the same about the area of a callee. -/
theorem Used.callee (used : Used H a m) (held : Held p H a) (deep : k ≤ a.depth)
    (fits : n ≤ k + a.top) : Used H (a.callee k d n) m := by
  have low := held.deep
  have bound := a.sp.isLt
  have base : (a.callee k d n).sp.toNat = a.sp.toNat - k := below_nat (by omega)
  refine ⟨⟨(held.low held.write deep fits).1, fun i hi => ?_⟩, fun x lo hi =>
    used.whole x lo (by omega)⟩
  change i < n at hi
  have top := (held.low held.write deep fits).1
  rw [below_nat (by omega)] at top
  have place : ((a.callee k d n).sp + BitVec.ofNat 64 i).toNat = a.sp.toNat - k + i := by
    rw [BitVec.toNat_add, base, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, fun mine => ?_, .inr (by rw [place, base]; omega)⟩
  · by_cases inner : i < k
    · exact used.whole _ (by rw [place]; omega) (by rw [place]; omega)
    have live := (used.area.2 (i - k) (by omega)).live
    convert live using 1
    apply BitVec.eq_of_toNat_eq
    rw [place, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have away := held.off_low (held.records _ mine) deep fits
  rw [BitVec.toNat_sub, place, below_nat (by omega)] at away
  omega

/-- A byte that is safe for the caller is safe for a callee. -/
theorem Held.safe (held : Held p H a) (safe : H.Safe a.sp m x) (deep : k ≤ a.depth) :
    H.Safe (a.sp - word k) m x := safe.deeper (by
  have low := held.deep
  rw [below_nat (by omega)]
  omega)

/-- An input of the caller is an input of a callee. -/
theorem Input.callee (h : Input p H a m x) (held : Held p H a) (deep : k + d ≤ a.depth)
    (fits : n ≤ k + a.top) : Input p H (a.callee k d n) m x :=
  ⟨h.read, held.off_callee h.away deep fits, held.safe h.safe (by omega)⟩

/-- Two steps in a row. -/
theorem Step.trans (h : Step H a spent m heap) (l : Step H a more heap out) :
    Step H a (spent + more) m out where
  grown := h.grown.trans l.grown
  kept x safe off := (l.kept x (safe.grown h.grown) off).trans (h.kept x safe off)

/-- A step that spares all bytes outside the area costs nothing. -/
theorem Step.stack (held : Held p H a) (same : ∀ x, a.Off x → heap x = m x) :
    Step H a 0 m heap where
  grown := .plain fun x mine => same x (held.records x mine)
  kept x _ off := same x off

/-- A step of a callee is a step of the caller. -/
theorem Step.caller (h : Step H (a.callee k d n) spent m heap) (held : Held p H a)
    (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) : Step H a spent m heap where
  grown := h.grown
  kept x safe off := h.kept x (held.safe safe (by omega)) (held.off_callee off deep fits)

/-- A step of a callee spares the part of the caller's frame above it. -/
theorem Step.above (h : Step H (a.callee k d n) spent m heap) (held : Held p H a)
    (used : Used H a m) (deep : k + d ≤ a.depth) (low : n ≤ k + off) (high : off < a.top) :
    heap (a.sp + word off) = m (a.sp + word off) := by
  refine h.kept _ (held.safe (used.area.2 off high) (by omega)) ?_
  have floor := held.deep
  have bound := (held.base held.write).1
  change d + n ≤ (a.sp + word off - (a.sp - word k - word d)).toNat
  rw [BitVec.sub_sub, word, word, word, ← BitVec.ofNat_add, ← word, ← word, BitVec.toNat_sub,
    below_nat (by omega), word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- An input stays an input. -/
theorem Input.after (h : Input p H a m x) (step : Step H a spent m heap) : Input p H a heap x :=
  ⟨h.read, h.away, h.safe.grown step.grown⟩

/-- An input byte keeps its value. -/
theorem Step.byte (step : Step H a spent m heap) (h : Input p H a m x) : heap x = m x :=
  step.kept x h.safe h.away

/-- A read of inputs keeps its value. -/
theorem Step.read (step : Step H a spent m heap) (h : Span (Input p H a m) b n) :
    readLE heap b n = readLE m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩]
    exact congrArg (fun b' : BitVec 8 => readLE m b n ||| (b'.zeroExtend 64 <<< (8 * n)))
      (step.byte (h.2 n (Nat.lt_succ_self n)))

/-- The runtime's view of the area survives a step. -/
theorem Used.after (used : Used H a m) (step : Step H a spent m heap) : Used H a heap where
  area := ⟨used.area.1, fun i hi => (used.area.2 i hi).grown step.grown⟩
  whole x low high := step.grown.live x (used.whole x low high)

/-- A free byte lies outside the area. -/
theorem Used.free_off (used : Used H a m) (held : Held p H a) (free : ¬H.live m x) :
    a.Off x := by
  by_contra! inside
  unfold Off at inside
  push Not at inside
  have live := ((used.callee (d := 0) held (Nat.le_refl _) (Nat.le_refl _)).area.2 _ inside).live
  change H.live m (a.sp - word a.depth + _) at live
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at live
  exact free live

/-- A range outside the area does not meet the frame and the argument slots. -/
theorem Held.apart (held : Held p H a) (span : Span a.Off b k) (deep : off + n ≤ a.top) :
    DisjointRead (a.sp + word off) n b k := fun i hi => held.off_high (span.2 i hi) deep

/-- A range outside the area does not meet a part of the area that starts
below the frame. -/
theorem Held.apart_low {l : Nat} (held : Held p H a) (span : Span a.Off b l) (deep : k ≤ a.depth)
    (fits : n ≤ k + a.top) : DisjointRead (a.sp - word k) n b l :=
  fun i hi => held.off_low (span.2 i hi) deep fits

end StackArea

end BtcLean.Impl.ISA
