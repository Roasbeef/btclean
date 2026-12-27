import BtcLean.Impl.ISA.LoopSteady

/-!
  # The saved stack of a P2SH input

  For a P2SH input btcd copies the main stack after the first script. After the
  second script it takes the redeem script and the other items from this copy.
  This module does not depend on the architecture.

  Checked claims:
  * The run of a script keeps the copy.
  * What a callee does with its stack area is a change that its caller allows.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine holds a copy of a stack. The rows of the copy start at `q`, and
they are inputs from then on. -/
structure Saved (p : Permissions) (I : Word → Prop) (m : Memory) (vm q : Word)
    (items : List Item) : Prop where
  /-- The first row. -/
  first : readLE m (vm + 264) 8 = q
  /-- The capacity. -/
  cap : readLE m (vm + 280) 8 = word items.length
  /-- The number of items and the rows. -/
  stack : Stacked p I m (vm + 272) q 1000 items
  /-- The rows are inputs. -/
  rows : Span (Seen p I) q (24 * items.length)
  /-- They are aligned. -/
  lined : q.toNat % 8 = 0

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {vm q : Word} {items : List Item}
  {j : Job} {w w' : Turn} {cost : Nat}

/-- Rows with the same words at another place. -/
theorem Rows.copied {array : Word} (h : Rows m array items)
    (same : ∀ k < items.length, ∀ x ∈ [(0 : Word), 8, 16],
      readLE heap (q + word (24 * k) + x) 8 = readLE m (array + word (24 * k) + x) 8) :
    Rows heap q items := by
  induction items with
  | nil => trivial
  | cons x rest ih =>
    simp only [List.length_cons] at same
    refine ⟨?_, ih h.2 fun k lt => same k (by omega)⟩
    have row := same rest.length (by omega)
    obtain ⟨one, two, three⟩ := h.1
    exact ⟨(row 0 (by simp)).trans one, (row 8 (by simp)).trans two, (row 16 (by simp)).trans three⟩

/-- The copy survives if its bytes do. -/
theorem Saved.kept (h : Saved p I m vm q items) (same : ∀ x, I x → J x ∧ heap x = m x)
    (words : ∀ x, Hits (vm + 264, 24) x → heap x = m x) (fits : vm.toNat + 440 ≤ 2 ^ 64) :
    Saved p J heap vm q items := by
  have small : (vm + 264).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (264 : Word).toNat = 264 from rfl]
    omega
  have at_ (off : Nat) (inner : off + 8 ≤ 24) :
      readLE heap (vm + (264 + word off)) 8 = readLE m (vm + (264 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part words small inner
  exact {
    first := (read_first words small (by decide)).trans h.first
    cap := (at_ 16 (by decide)).trans h.cap
    stack := ⟨(at_ 8 (by decide)).trans h.stack.1, h.stack.2.1, h.stack.2.2.1.kept
      fun off n inner => read_kept (P := I) (fun x mem => (same x mem).2)
        ((h.rows.mono fun _ s => s.2).field off n inner),
      fun x mem => item_kept (h.stack.2.2.2 x mem) same⟩
    rows := h.rows.mono fun x s => ⟨s.1, (same x s.2).1⟩
    lined := h.lined }

/-- The run of a script keeps the copy. -/
theorem Saved.went (h : Saved j.p w.I m j.pl.vm q items) (went : Went j w w' cost m heap)
    (ready : Primed j w m) : Saved j.p w'.I heap j.pl.vm q items :=
  h.kept (fun x mem => ⟨(went.inputs x).mpr (.inl mem),
      (ready.stretch (loop_stretch went.spent)).1 x mem⟩)
    (went.rest ready (j.pl.vm + 264, 24) (.tail _ (.head _))) ready.holds.engine.read.1

/-- A callee that works in its stack area and in free memory changes nothing for
its caller. -/
theorem step_spent {H : GoHeap} {a : StackArea} {g : Word} {start : Memory} {k n : Nat}
    (f : GoFrame p H a g I start m) (deep : k ≤ a.depth) (low : n ≤ k)
    (s : StackArea.Step H (a.callee k (a.depth - k) n) cost m heap) :
    GoSpent H a.sp [] cost m heap := by
  have floor := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  refine ⟨s.grown, fun x safe _ => s.kept x (safe.deeper (by
    change (a.sp - word k).toNat ≤ _
    omega)) ?_⟩
  unfold StackArea.Off StackArea.callee
  dsimp only
  have := x.isLt
  have := a.sp.isLt
  have inner : (a.sp - word k - word (a.depth - k)).toNat = a.sp.toNat - a.depth := by
    rw [StackArea.below_nat (by omega)]
    omega
  rw [BitVec.toNat_sub, inner]
  rcases safe.high with below | above <;> omega

end BtcLean.Impl.ISA.Loop
