import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.X86.PayToHashAppend
import BtcLean.Impl.ISA.X86.PayToHashFar
import BtcLean.Impl.ISA.X86.WitnessStartSetup

/-!
  # The row for the new script on x86-64

  verifyWitnessProgram appends a script to the list of the engine. A full list
  moves to a new array. Otherwise the script goes to the free row after the last
  one.

  Checked claims:
  * The facts on the free row survive every step that keeps the objects in use.
  * The row is apart from the engine words and the main stack.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine area_enter engineWrites moved_clear)

/-- The free row after the last script, if the array of the list has one. -/
def Setup.rows (v : Setup) : List (Word × Nat) :=
  if v.count < v.limit then [(v.list + word (24 * v.count), 24)] else []

/-- What the function may write outside of its frame. -/
abbrev Setup.writes (v : Setup) (vm main : Word) : List (Word × Nat) :=
  v.rows ++ engineWrites vm main

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {vm main b new : Word}
  {v : Setup} {m heap first : Memory} {cost n : Nat} {E : Fields}

/-- Both parts of the engine are apart from a range. -/
theorem engine_clear (one : DisjointRead vm 440 b n) (two : DisjointRead main (24 * 1003) b n) :
    Clear (engineWrites vm main) b n := fun r mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact moved_clear one r mem
  · obtain rfl := List.mem_singleton.mp mem
    exact two

/-- The function may write the free row. It is apart from the engine and from the main
stack. -/
def Free (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (vm main : Word)
    (v : Setup) (m : Memory) : Prop :=
  ∀ r ∈ v.rows, GoOwned p H a I r.1 r.2 m ∧ DisjointRead vm 440 r.1 r.2 ∧
    DisjointRead main (24 * 1003) r.1 r.2

/-- The row stays free while the objects in use stay in use. -/
theorem Free.after (h : Free p H a I vm main v m) (grown : H.Grown cost m heap) :
    Free p H a I vm main v heap :=
  fun r mem => ⟨(h r mem).1.after grown, (h r mem).2⟩

/-- The row as a callee sees it. -/
theorem Free.callee {g : Word} {J : Word → Prop} {k d top : Nat} {start : Memory}
    (h : Free p H a I vm main v m) (frame : GoFrame p H a g J start m) (deep : k + d ≤ a.depth)
    (fits : top ≤ k + a.top) : Free p H (a.callee k d top) I vm main v m :=
  fun r mem => ⟨(h r mem).1.callee frame deep fits, (h r mem).2⟩

/-- The row at the entry of a callee. -/
theorem Free.enter {L : Layout} {l : Fields} {sp g x ret : Word} {depth d slots : Nat}
    {J : Word → Prop} {start : Memory} {u : State}
    (h : Free p H ⟨sp, depth, L.top⟩ I vm main v m)
    (k : Kept p H L sp g depth J start first l cost m) (at_ : Enters x ret sp g m u)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top) :
    Free p H ⟨u.regs 4, d, slots⟩ I vm main v u.mem := by
  have inner := k.rebase.entered at_ (by omega)
  rw [← area_enter (depth := depth) (slots := L.top) at_]
  exact (h.after inner.effect.grown).callee inner.frame deep fits

/-- The new script has its row in the list at `new`. The row was not in use at the
entry, or it is the free row of the old list. -/
structure Row (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (vm main : Word)
    (v : Setup) (new : Word) (first m : Memory) : Prop where
  /-- The function may write it. -/
  own : GoOwned p H a I (new + word (24 * v.count)) 24 m
  /-- It is apart from the engine and from the main stack. -/
  apart : DisjointRead vm 440 (new + word (24 * v.count)) 24 ∧
    DisjointRead main (24 * 1003) (new + word (24 * v.count)) 24
  /-- It is new, or it is the free row. -/
  fresh : (∀ i, i < 24 → ¬H.live first (new + word (24 * v.count) + word i)) ∨
    (new + word (24 * v.count), 24) ∈ v.rows
  /-- The list is aligned. -/
  lined : new.toNat % 8 = 0

/-- The row stays in place. -/
theorem Row.after (h : Row p H a I vm main v new first m) (grown : H.Grown cost m heap) :
    Row p H a I vm main v new first heap :=
  { h with own := h.own.after grown }

/-- The free row of a list that has one. -/
theorem Free.row (h : Free p H a I vm main v m) (more : v.count < v.limit)
    (lined : v.list.toNat % 8 = 0) : Row p H a I vm main v v.list first m := by
  have mem : (v.list + word (24 * v.count), 24) ∈ v.rows := by
    rw [Setup.rows, ite_eq_left more]
    exact .head _
  exact ⟨(h _ mem).1, (h _ mem).2, .inr mem, lined⟩

/-- A row of a new array. -/
theorem Row.fresh_part (e : Engine p H a I m vm main E)
    (own : GoOwned p H a I new n heap) (free : ∀ i, i < n → ¬H.live m (new + word i))
    (old : ∀ i, i < n → ¬H.live first (new + word i)) (inside : 24 * v.count + 24 ≤ n)
    (lined : new.toNat % 8 = 0) : Row p H a I vm main v new first heap := by
  have at_ (i : Nat) : new + word (24 * v.count) + word i = new + word (24 * v.count + i) := by
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
  have away {b : Word} {k : Nat} (safe : ∀ i, i < k → H.live m (b + word i)) :
      DisjointRead b k (new + word (24 * v.count)) 24 := by
    intro i lt
    by_contra! inside'
    obtain ⟨o, less, eq⟩ := Hits.offset (r := (b, k)) inside'
    refine free (24 * v.count + i) (by omega) ?_
    rw [← at_]
    exact eq ▸ safe o less
  refine ⟨PayToHash.part_owned own _ _ inside, ⟨away fun i lt => (e.whole.2.1.2 i lt).live,
    away fun i lt => (e.table.safe.2 i lt).live⟩, .inl fun i lt => ?_, lined⟩
  rw [at_]
  exact old _ (by omega)

end BtcLean.Impl.ISA.X86.WitnessStart
