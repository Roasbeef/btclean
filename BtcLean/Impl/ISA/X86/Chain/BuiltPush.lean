import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.TempPlace
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# A script from the last push on x86-64

Two functions of Core copy the data of the last push from a local vector into a
local script object. `BuiltPush` describes the vector and the place of the copy.

Checked claims:

* `BuiltPush.after`: both survive stores to other parts of the stack.
* `BuiltPush.fill`: both survive the copy of the bytes.
* `BuiltPush.away`: the place is apart from what was in use at the start.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Since TempPlace changes_copy changes_frozen taken_part)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {S : Word × Nat} {vec a b d x : Word}
  {m heap out : Memory} {spent c k : Nat} {data : List UInt8}

/-- The local vector at `vec` has the bytes `data` in the block at `b`. The script
object at `a` has the place `d` for them. The stack is `S`. -/
structure BuiltPush (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (vec a : Word)
    (m : Memory) (spent : Nat) (data : List UInt8) (b : Word) (c : Nat) (d : Word)
    (heap : Memory) : Prop where
  /-- The vector. -/
  held : HeldVector (user p) H S vec m spent data b c heap
  /-- The place. -/
  place : TempPlace (user p) H S m a data.length d heap
  /-- The place is apart from the block of the vector. -/
  off : Apart (d, data.length) (b, c)

/-- Stores to other parts of the stack. -/
theorem BuiltPush.after {q : Word × Nat} (h : BuiltPush p H S vec a m spent data b c d heap)
    (stores : Changes [q] heap out) (part : Part q S) (own : RV64.Span (writes p) q.1 q.2)
    (object : Part (vec, 24) S) (offVector : Apart q (vec, 24)) (offObject : Apart q (a, 8)) :
    BuiltPush p H S vec a m spent data b c d out := by
  obtain ⟨held, place, off⟩ := h
  have still := changes_frozen (p := user p) stores (by simpa using own)
  have step := Since.changes (H := H) stores
    (by simpa using taken_part (held.since.owned (a := S.1) (n := S.2) place.taken) part)
  refine ⟨held.after step still place.taken object (by simp)
    (by simpa using .inl ⟨part, offVector⟩), place.after step fun _ => ?_, off⟩
  have := changes_copy stores (a := a) (n := 8) (by simpa using offObject)
  x_fact

/-- The copy of the bytes. -/
theorem BuiltPush.fill (h : BuiltPush p H S vec a m spent data b c d heap)
    (stores : Changes [(d, data.length)] heap out) (object : Part (vec, 24) S)
    (gap : Apart (a, 28) (vec, 24)) : BuiltPush p H S vec a m spent data b c d out := by
  obtain ⟨held, place, off⟩ := h
  have still := changes_frozen (p := user p) stores (by simpa using place.own.write)
  have step := Since.changes (H := H) stores (by simpa using place.used held.since)
  refine ⟨held.after step still place.taken object (by simp) ?_, place.fill held.since stores, off⟩
  rw [List.forall_mem_singleton]
  exact place.part.imp (fun h => ⟨h, place.off object gap⟩) fun h => ⟨h, off⟩

/-- The place is apart from a range that was in use and that is apart from the
object. -/
theorem BuiltPush.away (h : BuiltPush p H S vec a m spent data b c d heap)
    (taken : H.Owned m x k) (gap : Apart (a, 28) (x, k)) : Apart (d, data.length) (x, k) := by
  rcases h.place.place with ⟨le, rfl⟩ | ⟨_, _, _, _, fresh⟩
  · exact (gap.symm.mono_right (.head le)).symm
  · exact fresh.apart taken

end BtcLean.Impl.ISA.X86.Chain
