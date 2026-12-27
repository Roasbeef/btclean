import BtcLean.Impl.ISA.RV64.Decode.CutAny
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # Scripts with their own memory

  The transaction reader stages all scripts in a shared buffer. At its end it copies them
  into one array and lets every slice point into this array. A cell is the address of a
  slice with the bytes that it has.

  Checked claims:

  * `Copied.step`: one more slice points into the new array.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The number of bytes of these scripts. -/
def cellBytes (cs : List (Word × List UInt8)) : Nat := (cs.map fun c => c.2.length).sum

/-- One of these slices has the address `x`. -/
def InCells (cs : List (Word × List UInt8)) (x : Word) : Prop := ∃ c ∈ cs, Hits (c.1, 24) x

/-- The slice of the cell has its bytes at offset `o` of the array at `Z`. An empty slice
points to the start of the array. -/
structure Moved (heap : Memory) (Z : Word) (o : Nat) (c : Word × List UInt8) : Prop where
  /-- The address. -/
  ptr : readLE heap c.1 8 = if c.2.length = 0 then Z else Z + BitVec.ofNat 64 o
  /-- The length. -/
  len : readLE heap (c.1 + 8#64) 8 = BitVec.ofNat 64 c.2.length
  /-- The capacity. -/
  cap : readLE heap (c.1 + 16#64) 8 = BitVec.ofNat 64 c.2.length
  /-- The bytes. -/
  bytes : Symbolic.Bytes heap (Z + BitVec.ofNat 64 o) c.2

variable {W K : List (Word × Nat)} {M m heap : Memory} {Z : Word} {o : Nat}
  {done todo : List (Word × List UInt8)} {c : Word × List UInt8}

/-- The memory `heap` differs from `m` by one cell and its bytes at offset `o`. -/
structure CopyStep (W K : List (Word × Nat)) (Z : Word) (o : Nat) (c : Word × List UInt8)
    (m heap : Memory) : Prop where
  /-- Other parts of the transaction are kept. -/
  other : Outside W (Hits (c.1, 24)) m heap
  /-- Other parts of the new array are kept. -/
  array : ∀ o' n, o' + n ≤ o → Same (Z + BitVec.ofNat 64 o', n) m heap
  /-- The staged scripts are kept. -/
  kept : ∀ q ∈ K, Same q m heap
  /-- The slice points into the array. -/
  moved : Moved heap Z o c

/-- The scripts `done` were copied, and the scripts `todo` were not. All else is as in the
memory `M` from the start of the loop. -/
structure Copied (W K : List (Word × Nat)) (Z : Word) (done todo : List (Word × List UInt8))
    (M heap : Memory) : Prop where
  /-- Other parts of the transaction are kept. -/
  other : Outside W (InCells (done ++ todo)) M heap
  /-- The staged scripts are kept. -/
  kept : ∀ q ∈ K, Same q M heap
  /-- The slices that were copied. -/
  moved : ∀ c ∈ done, ∃ o, o + c.2.length ≤ cellBytes done ∧ Moved heap Z o c
  /-- The other slices are as before. -/
  left : ∀ c ∈ todo, Same (c.1, 24) M heap

/-- Stores to other places keep a slice and its bytes. -/
theorem Moved.same (h : Moved m Z o c) (one : Same (c.1, 24) m heap)
    (two : Same (Z + BitVec.ofNat 64 o, c.2.length) m heap) : Moved heap Z o c where
  ptr := (one.read (by region)).trans h.ptr
  len := (one.read (by region)).trans h.len
  cap := (one.read (by region)).trans h.cap
  bytes := Symbolic.Bytes.same h.bytes rfl two

/-- Nothing was copied. -/
theorem Copied.start : Copied W K Z [] todo M M where
  other _ _ _ _ _ := rfl
  kept _ _ _ _ := rfl
  moved c mem := nomatch mem
  left _ _ _ _ := rfl

/-- One more slice points into the new array. -/
theorem Copied.step (h : Copied W K Z done (c :: todo) M m)
    (step : CopyStep W K Z (cellBytes done) c m heap)
    (apart : (done ++ c :: todo).Pairwise fun a b => Apart (a.1, 24) (b.1, 24))
    (inside : ∀ a ∈ done ++ c :: todo, Inside [(a.1, 24)] W) :
    Copied W K Z (done ++ [c]) todo M heap := by
  obtain ⟨-, two, three⟩ := List.pairwise_append.mp apart
  have size : cellBytes (done ++ [c]) = cellBytes done + c.2.length := by
    simp [cellBytes]
  refine ⟨fun q mem x hit off => ?_, fun q mem x hit =>
    (step.kept q mem x hit).trans (h.kept q mem x hit), fun a mem => ?_, fun a mem x hit => ?_⟩
  · rw [List.append_assoc] at off
    exact (step.other q mem x hit fun bad => off ⟨c, by simp, bad⟩).trans
      (h.other q mem x hit off)
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨o, fit, moved⟩ := h.moved a mem
      refine ⟨o, by omega, moved.same ?_ (step.array _ _ fit)⟩
      exact step.other.same (inside a (List.mem_append_left _ mem)) fun x hit bad =>
        three a mem c (.head _) x hit bad
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, by omega, step.moved⟩
  · refine (step.other.same (inside a (List.mem_append_right _ (.tail _ mem)))
      (fun x hit bad => ?_) x hit).trans (h.left a (.tail _ mem) x hit)
    exact (List.pairwise_cons.mp two).1 a mem x bad hit

end BtcLean.Impl.ISA.RV64.Decode
