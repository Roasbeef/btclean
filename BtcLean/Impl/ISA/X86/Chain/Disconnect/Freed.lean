import BtcLean.Impl.ISA.RV64.Chain.SinceGone
import BtcLean.Impl.ISA.X86.Chain.Disconnect.UndoData

/-!
# The blocks that the destructor of the undo data returns

`DisconnectBlock` ends with the destructor of its undo data, which returns the blocks of the
undo data in a fixed order. `Freed` describes the memory after the destructor has dealt with the
first of these blocks. It may skip a block that belongs to the view by then.

Checked claims:

* `Freed.copy`, `Freed.kept`, `Freed.block`, `Freed.owned`: the view, and bytes and
  blocks apart from the blocks that it has dealt with, stay as they are.
* `Freed.skip`, `Freed.release`, `Freed.stores`: the steps of the destructor.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since undoBlocks coinBlock)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The blocks of the undo data in the order in which the destructor returns them. -/
def destroyOrder (b : Word) (cap : Nat) (rows : List UndoRow) : List (Word × Nat) :=
  rows.flatMap (fun row => undoBlocks row.coins ++ [(row.data, 48 * row.cap)]) ++ [(b, 24 * cap)]

/-- They are the blocks of the undo data. -/
theorem destroyOrder_perm (b : Word) (cap : Nat) (rows : List UndoRow) :
    (destroyOrder b cap rows).Perm (undoDataRanges b cap rows) := by
  unfold destroyOrder undoDataRanges
  refine (List.perm_append_comm).trans (List.Perm.cons _ ?_)
  exact List.Perm.flatMap_left rows fun row _ => List.perm_append_comm

/-- The destructor has dealt with the blocks `pre` since the memory `m`. It returned some of
them, all apart from the view `F`, and wrote only the stack `T`. -/
structure Freed {p : Permissions} (H : Heap (UserData p)) (T F pre : List (Word × Nat))
    (m heap : Memory) : Prop where
  /-- The blocks that it returned. -/
  gone : ∃ gone, Since H gone T 0 m heap ∧
    ∀ x ∈ gone, x ∈ pre ∧ 0 < x.2 ∧ ∀ f ∈ F, Apart f x
  /-- The constants and the code. -/
  same : Frozen (user p) m heap

variable {p : Permissions} {H : Heap (UserData p)} {T F pre : List (Word × Nat)}
  {m heap out : Memory} {a : Word} {n : Nat}

/-- Nothing has happened yet. -/
theorem Freed.start : Freed H T F [] m m :=
  ⟨⟨[], Since.parts (S := []) .refl (by simp), by simp⟩, .refl⟩

/-- Bytes in use stay in use. -/
theorem Freed.owned (h : Freed H T F pre m heap) (own : H.Owned m a n)
    (off : ∀ x ∈ pre, Apart x (a, n)) : H.Owned heap a n := by
  obtain ⟨⟨gone, since, inside⟩, -⟩ := h
  exact since.mine own fun g mem => off g (inside g mem).1

/-- They keep their values. -/
theorem Freed.copy (h : Freed H T F pre m heap) (own : H.Owned m a n)
    (off : ∀ x ∈ pre, Apart x (a, n)) (gap : ∀ q ∈ T, Apart q (a, n)) :
    Copy m heap a a n := by
  obtain ⟨⟨gone, since, inside⟩, -⟩ := h
  exact since.kept own (fun g mem => off g (inside g mem).1) gap

/-- So do the bytes of the view. -/
theorem Freed.kept (h : Freed H T F pre m heap) (mem : (a, n) ∈ F) (own : H.Owned m a n)
    (gap : ∀ q ∈ T, Apart q (a, n)) : Copy m heap a a n := by
  obtain ⟨⟨gone, since, inside⟩, -⟩ := h
  exact since.kept own (fun g hit => ((inside g hit).2.2 _ mem).symm) gap

/-- So do the blocks. -/
theorem Freed.block (h : Freed H T F pre m heap) (pos : 0 < n) (nonzero : a ≠ 0#64)
    (live : H.block m a n) (off : ∀ x ∈ pre, Apart x (a, n)) : H.block heap a n := by
  obtain ⟨⟨gone, since, inside⟩, -⟩ := h
  refine since.blocks a n pos nonzero live fun g mem eq => ?_
  have some := (inside g mem).2.1
  refine off g (inside g mem).1 a ?_ ?_
  · rw [Hits, ← eq, BitVec.sub_self]
    exact some
  · rw [Hits, BitVec.sub_self]
    exact pos

/-- It skips blocks. -/
theorem Freed.skip (h : Freed H T F pre m heap) (more : List (Word × Nat)) :
    Freed H T F (pre ++ more) m heap := by
  obtain ⟨⟨gone, since, inside⟩, same⟩ := h
  exact ⟨⟨gone, since, fun x mem => ⟨List.mem_append_left _ (inside x mem).1,
    (inside x mem).2⟩⟩, same⟩

/-- It returns a block. -/
theorem Freed.release {S : List (Word × Nat)} (h : Freed H T F pre m heap)
    (g : H.Release S heap out a n) (part : ∀ q ∈ S, ∃ t ∈ T, Part q t) (pos : 0 < n)
    (off : ∀ f ∈ F, Apart f (a, n)) (frozen : Frozen (user p) heap out) :
    Freed H T F (pre ++ [(a, n)]) m out := by
  obtain ⟨⟨gone, since, inside⟩, same⟩ := h
  refine ⟨⟨gone ++ [(a, n)], since.returned g part, fun x mem => ?_⟩, same.trans frozen⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨List.mem_append_left _ (inside x mem).1, (inside x mem).2⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨List.mem_append_right _ mem, pos, off⟩

/-- It writes its stack. -/
theorem Freed.stores {S : List (Word × Nat)} (h : Freed H T F pre m heap)
    (changes : Changes S heap out) (own : ∀ q ∈ S, H.Owned heap q.1 q.2)
    (part : ∀ q ∈ S, ∃ t ∈ T, Part q t) (frozen : Frozen (user p) heap out) :
    Freed H T F pre m out := by
  obtain ⟨⟨gone, since, inside⟩, same⟩ := h
  refine ⟨⟨gone, ?_, inside⟩, same.trans frozen⟩
  have step := since.follow ((Since.changes changes own).parts part)
  rwa [List.append_nil] at step

end BtcLean.Impl.ISA.X86.Chain
