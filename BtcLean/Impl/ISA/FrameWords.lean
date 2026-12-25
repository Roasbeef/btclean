import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.GoSpent

/-!
  # The saved words of a frame as a list

  A long routine keeps many values in its frame. This module names the known
  words of the frame by a list of offsets and values. After a run of stores the
  new list follows by computation. After a call the whole list survives.

  Checked claims:
  * The stores give a new list, and every kept entry is checked by evaluation.
  * A list of words survives a call that changes only argument slots and other
    objects.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Segwit (Fields puts look misses puts_look gap_disjoint)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame at `sp` holds these words at these offsets. -/
def FrameWords (m : Memory) (sp : Word) (l : List (Nat × Word)) : Prop :=
  ∀ q ∈ l, readLE m (sp + word q.1) 8 = q.2

namespace FrameWords

variable {p : Permissions} {H : GoHeap} {a : StackArea} {sp g b v : Word} {I : Word → Prop}
  {start m heap : Memory} {l q : List (Nat × Word)} {f : Fields} {rs : List (Word × Nat)}
  {cost off n : Nat}

/-- The value at an offset of the list. -/
theorem get (h : FrameWords m sp l) (found : l.lookup off = some v) :
    readLE m (sp + word off) 8 = v := by
  induction l with
  | nil => cases found
  | cons r l ih =>
    rw [List.lookup_cons] at found
    cases same : off == r.1 with
    | true =>
      rw [same] at found
      rw [eq_of_beq same, ← Option.some.inj found]
      exact h r (.head _)
    | false =>
      rw [same] at found
      exact ih (fun s mem => h s (.tail _ mem)) found

/-- A part of the list, in any order. -/
theorem pick (h : FrameWords m sp l)
    (sub : q.map (fun r => l.lookup r.1) = q.map (fun r => some r.2)) : FrameWords m sp q :=
  fun r mem => h.get (List.map_inj_left.mp sub r mem)

/-- The words after a run of stores. -/
theorem puts (h : FrameWords m sp l)
    (next : q.map (fun r => look r.1 f (l.lookup r.1)) = q.map (fun r => some r.2)) :
    FrameWords (puts m sp f) sp q := fun r mem =>
  puts_look (fun _ known => h.get known) (List.map_inj_left.mp next r mem)

/-- The words after the stretch of a routine that spares them. -/
theorem spent (h : FrameWords m sp l) (e : GoSpent H sp rs cost m heap)
    (safe : ∀ r ∈ l, Span (H.Safe sp m) (sp + word r.1) 8)
    (clear : ∀ r ∈ l, Clear rs (sp + word r.1) 8) : FrameWords heap sp l := fun r mem =>
  (e.read (safe r mem) (clear r mem)).trans (h r mem)

/-- The offsets of the list lie in the frame, below `top`, and outside the
argument slots of a callee at offsets from 8 to `free`. -/
def Inner (l : List (Nat × Word)) (free top : Nat) : Bool :=
  l.all fun r => (Nat.beq r.1 0 || Nat.ble free r.1) && Nat.ble (r.1 + 8) top

/-- The words after a call that changes only its argument slots and ranges
outside the frame. -/
theorem call (h : FrameWords m a.sp l) (f : GoFrame p H a g I start m)
    (e : GoSpent H a.sp ((a.sp + word 8, n) :: rs) cost m heap)
    (inner : Inner l (8 + n) a.top = true) (small : a.top ≤ 4096 ∧ 8 + n ≤ 4096)
    (far : ∀ r ∈ rs, DisjointRead r.1 r.2 a.sp a.top) : FrameWords heap a.sp l := by
  simp only [Inner, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.ble_eq] at inner
  refine h.spent e (fun r mem => f.slot (inner r mem).2) fun r mem s one => ?_
  obtain ⟨place, fits⟩ := inner r mem
  rcases List.mem_cons.mp one with rfl | other
  · exact gap_disjoint (by omega) (by omega) (by omega)
  exact (far s other).field r.1 8 fits

end FrameWords

end BtcLean.Impl.ISA
