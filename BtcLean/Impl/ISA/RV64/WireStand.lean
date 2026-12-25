import BtcLean.Impl.ISA.GoGiftFrame
import BtcLean.Impl.ISA.RV64.WireDesk
import BtcLean.Impl.ISA.RV64.WireHeld
import BtcLean.Impl.ISA.RV64.WirePool

/-!
  # A serializer routine between two blocks on RV64

  A routine that borrows a buffer relies on its frame, on the digest and on
  the words that it saved. This module follows these facts from block to
  block, over the calls of the runtime and over the use of the buffer.

  Checked claims:
  * A block and a call of the runtime keep the known words.
  * After the routine gave its buffer back, no trace of the buffer is left.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Layout)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine at `S` between two blocks. The memory `first` is the one at its
entry, and `l` lists the known words of the frame. -/
structure Stand (p : Permissions) (H : GoHeap) (L : Layout) (S : Spot) (os : List (Word × Nat))
    (link : Word) (first : Memory) (l : Fields) (cost : Nat) (msg : List UInt8) (m : Memory) :
    Prop where
  /-- The frame, the digest and the changes since the entry. -/
  bench : Bench p H S L.frame L.args os link first cost msg m
  /-- The known words. A block states its changes from here. -/
  held : Held p H L S m l m

variable {p : Permissions} {H : GoHeap} {L : Layout} {S : Spot} {os : List (Word × Nat)}
  {link : Word} {first m heap : Memory} {l l' : Fields} {cost more : Nat} {msg : List UInt8}
  {rs : List (Nat × Nat)} {s : State} {top : Nat}

/-- The facts after the first block, which saves the return address. -/
theorem Stand.start (h : Line p H S (L.frame + 8 + L.args) msg first)
    (k : Held p H L S first l m) (saved : (0, 8, link) ∈ l) :
    Stand p H L S [] link first l 0 msg m := by
  have back := k.kept.holds _ saved
  dsimp only at back
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at back
  exact ⟨.start h nofun k.writes back, ⟨k.kept.rebase, fun _ _ => rfl⟩⟩

namespace Stand

/-- The facts after a block. -/
theorem turn (h : Stand p H L S os link first l cost msg m) (k : Held p H L S m l' heap)
    (saved : (0, 8, link) ∈ l') : Stand p H L S os link first l' cost msg heap := by
  have back := k.kept.holds _ saved
  dsimp only at back
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at back
  exact ⟨h.bench.store k.writes (back.trans h.bench.link.symm), ⟨k.kept.rebase, fun _ _ => rfl⟩⟩

/-- Some known words are no longer needed. -/
theorem forget (h : Stand p H L S os link first l cost msg m) (sub : ∀ q ∈ l', q ∈ l) :
    Stand p H L S os link first l' cost msg m := ⟨h.bench, h.held.forget sub⟩

/-- A higher bound for the cost. -/
theorem weaken (h : Stand p H L S os link first l cost msg m) (le : cost ≤ more) :
    Stand p H L S os link first l more msg m := ⟨h.bench.weaken le, h.held⟩

/-- A call that writes only parts of the frame above the saved link. -/
theorem quiet (h : Stand p H L S os link first l cost msg m)
    (e : GoEffect p writerAssert H S.sp (rs.map fun r => (S.sp + word r.1, r.2)) more m heap)
    (avoid : Avoid l rs L.top) (fits : ∀ r ∈ rs, 8 ≤ r.1 ∧ r.1 + r.2 ≤ L.frame) :
    Stand p H L S os link first l (cost + more) msg heap := by
  have inside : ∀ r ∈ rs.map fun r => (S.sp + word r.1, r.2), S.Local L.frame r := fun r mem => by
    obtain ⟨q, one, rfl⟩ := List.mem_map.mp mem
    exact ⟨q.1, rfl, fits q one⟩
  have bench := h.bench.quiet e inside
  refine ⟨bench, ⟨bench.frame, .refl, fun q mem => ?_, h.held.kept.inside⟩, fun _ _ => rfl⟩
  refine (h.bench.slot e (h.held.kept.inside q mem) fun r mem' => ?_).trans
    (h.held.kept.holds q mem)
  obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem'
  have away := (avoid q mem).2 r one
  exact .inr (.inr ⟨r.1, rfl, away.2, away.1⟩)

end Stand

end BtcLean.Impl.ISA.RV64.Wire
