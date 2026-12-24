import BtcLean.Impl.ISA.Core.StackItemsBacking
import BtcLean.Impl.ISA.Core.SequencePoolSpace

/-!
  # A represented item below an empty top item

  An empty lower item has a null header. A nonempty one owns its bytes.
  The empty top item adds a header and no storage in either case.

  Checked claims:
  * The protected storage is that of the lower item alone.
  * One allocation for a nonempty lower item represents both headers.
  * The pair ends below the third payload slot of the common pool.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV (Word)

variable {ptr array : Word} {bytes : List UInt8} {live readable writable : Word → Prop} {n : Nat}

/-- The lower item with its pointer when it has bytes, and an empty
item with a null pointer above it. -/
abbrev emptyTop (ptr : Word) (bytes : List UInt8) : Items :=
  [(if bytes = [] then 0 else ptr, bytes), (0, [])]

/-- Neither null header protects a byte. -/
theorem withEmptyTop (live : Word → Prop) (ptr : Word) (bytes : List UInt8) :
    withItems live (emptyTop ptr bytes) = withItems live [(ptr, bytes)] := by
  funext x
  by_cases h : bytes = [] <;> simp [withItems, emptyTop, h]

/-- The pair is represented once a nonempty lower item has its
own readable and writable allocation. -/
theorem Backed.emptyTop
    (fresh : 0 < bytes.length → Heap.Fresh live readable writable 0 0 ptr bytes.length) :
    Backed live readable writable (emptyTop ptr bytes) := by
  by_cases h : bytes = []
  · subst h
    exact ⟨by simp [StackItems.emptyTop], by simp [buffers, StackItems.emptyTop, Owned]⟩
  have pos := List.length_pos_iff.mpr h
  have same : buffers (StackItems.emptyTop ptr bytes) = [(ptr, bytes)] := by
    simp [buffers, StackItems.emptyTop, h]
  have empty : withItems live [] = live := by
    funext x
    simp [withItems]
  refine ⟨?_, ?_⟩
  · intro a mem
    simpa [StackItems.emptyTop, Ne.symm h] using mem
  rw [same]
  exact ⟨pos, by rw [empty]; exact fresh pos, trivial⟩

end BtcLean.Impl.ISA.Core.StackItems

namespace BtcLean.Impl.ISA.Core.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word)
open StackItems (emptyTop withItems)

variable {live : Word → Prop} {bytes : List UInt8}

/-- A lower item in payload zero ends before payload one, so the pair
certainly ends before payload two. -/
theorem Low.emptyTop (low : Low live) (size : bytes.length ≤ 520) :
    Earlier live (emptyTop (payload 0) bytes) := by
  have one : Earlier live [(payload 0, bytes)] := low.empty.append (by decide) size
  intro x held
  rw [StackItems.withEmptyTop] at held
  exact (one x held).trans_le (by simp [StackItems.emptyTop])

/-- An empty item extends the stack without occupying payload storage. -/
theorem Earlier.appendEmpty {items : StackItems.Items} (h : Earlier live items) :
    Earlier live (items ++ [(0, [])]) := by
  intro x held
  have old : withItems live items x := by
    simpa [withItems, or_and_right, exists_or] using held
  have before := h x old
  rw [List.length_append]
  omega

end BtcLean.Impl.ISA.Core.SequencePool
