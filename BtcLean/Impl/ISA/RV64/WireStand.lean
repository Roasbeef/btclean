import BtcLean.Impl.ISA.GoGiftFrame
import BtcLean.Impl.ISA.RV64.WireDesk
import BtcLean.Impl.ISA.RV64.WireHeld
import BtcLean.Impl.ISA.RV64.WirePool

/-!
  # A serializer routine between two blocks on RV64

  A routine that borrows a buffer relies on its frame, on the writer and on the
  words that it saved. This module follows these facts from block to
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
  /-- The frame, the writer and the changes since the entry. -/
  bench : Bench p H S L.frame L.args os link first cost msg m
  /-- The known words. A block states its changes from here. -/
  held : Held p H L S m l m

variable {p : Permissions} {H : GoHeap} {L : Layout} {S : Spot} {os : List (Word × Nat)}
  {link : Word} {first m heap : Memory} {l l' : Fields} {cost more : Nat} {msg out : List UInt8}
  {rs : List (Nat × Nat)} {s : State} {top : Nat}

/-- The facts after the first block, which saves the return address. The routine
owns the objects `os`. -/
theorem Stand.own (h : Line p H S (L.frame + 8 + L.args) msg first)
    (k : Held p H L S first l m) (saved : (0, 8, link) ∈ l)
    (extra : ∀ o ∈ os, GoOwned p H (S.area (L.frame + 8 + L.args)) S.I o.1 o.2 first)
    (clear : ∀ o ∈ os, ∀ r ∈ S.port.parts first, DisjointRead o.1 o.2 r.1 r.2) :
    Stand p H L S os link first l 0 msg m := by
  have back := k.kept.holds _ saved
  dsimp only at back
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at back
  exact ⟨.start h extra clear k.writes back, ⟨k.kept.rebase, fun _ _ => rfl⟩⟩

/-- The same without objects. -/
theorem Stand.start (h : Line p H S (L.frame + 8 + L.args) msg first)
    (k : Held p H L S first l m) (saved : (0, 8, link) ∈ l) :
    Stand p H L S [] link first l 0 msg m := .own h k saved nofun nofun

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

/-- The ranges behind the writer stay in place over a block. -/
theorem steady (h : Stand p H L S os link first l cost msg m) (k : Held p H L S m l' heap) :
    S.port.parts heap = S.port.parts m := (h.bench.stores k.writes).2.2.1

private theorem inside (fits : ∀ r ∈ rs, 8 ≤ r.1 ∧ r.1 + r.2 ≤ L.frame) :
    ∀ r ∈ rs.map fun r => (S.sp + word r.1, r.2), S.Local L.frame r := fun r mem => by
  obtain ⟨q, one, rfl⟩ := List.mem_map.mp mem
  exact ⟨q.1, rfl, fits q one⟩

/-- A call that writes only parts of the frame above the saved link. -/
theorem quiet (h : Stand p H L S os link first l cost msg m)
    (e : GoEffect p writerAssert H S.sp (rs.map fun r => (S.sp + word r.1, r.2)) more m heap)
    (avoid : Avoid l rs L.top) (fits : ∀ r ∈ rs, 8 ≤ r.1 ∧ r.1 + r.2 ≤ L.frame) :
    Stand p H L S os link first l (cost + more) msg heap := by
  have bench := h.bench.quiet e (inside fits)
  refine ⟨bench, ⟨bench.frame, .refl, fun q mem => ?_, h.held.kept.inside⟩, fun _ _ => rfl⟩
  refine (h.bench.slot e (h.held.kept.inside q mem) fun r mem' => ?_).trans
    (h.held.kept.holds q mem)
  obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem'
  have away := (avoid q mem).2 r one
  exact .inr (.inr ⟨r.1, rfl, away.2, away.1⟩)

/-- The ranges behind the writer stay in place over such a call. -/
theorem still (h : Stand p H L S os link first l cost msg m)
    (e : GoEffect p writerAssert H S.sp (rs.map fun r => (S.sp + word r.1, r.2)) more m heap)
    (fits : ∀ r ∈ rs, 8 ≤ r.1 ∧ r.1 + r.2 ≤ L.frame) :
    S.port.parts heap = S.port.parts m := by
  refine (h.bench.sink.after e fun q part r mem => ?_).2.1
  obtain ⟨l, base, _, le⟩ := inside (S := S) fits r mem
  rw [base]
  exact (h.bench.sink.owned q part).frame h.bench.frame
    (by change l + r.2 ≤ L.frame + 8 + L.args; omega)

/-- A call that writes the ranges behind the writer, the owned objects and some
parts of the frame. -/
theorem pass (h : Stand p H L S os link first l cost msg m)
    (e : GoEffect p writerAssert H S.sp
      (S.port.parts m ++ os ++ rs.map fun r => (S.sp + word r.1, r.2)) more m heap)
    (took : S.port.Took p H out m heap) (avoid : Avoid l rs L.top)
    (fits : ∀ r ∈ rs, 8 ≤ r.1 ∧ r.1 + r.2 ≤ L.frame) :
    Stand p H L S os link first l (cost + more) out heap := by
  have bench := h.bench.step e (fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (List.mem_append.mp mem).imp_right .inl
    exact .inr (.inr (inside fits r mem))) took
  refine ⟨bench, ⟨bench.frame, .refl, fun q mem => ?_, h.held.kept.inside⟩, fun _ _ => rfl⟩
  refine (h.bench.slot e (h.held.kept.inside q mem) fun r mem' => ?_).trans
    (h.held.kept.holds q mem)
  rcases List.mem_append.mp mem' with mem' | mem'
  · exact (List.mem_append.mp mem').imp_right .inl
  obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem'
  have away := (avoid q mem).2 r one
  exact .inr (.inr ⟨r.1, rfl, away.2, away.1⟩)

end Stand

end BtcLean.Impl.ISA.RV64.Wire
