import BtcLean.Impl.ISA.RV64.Chain.Model.Boxed
import BtcLean.Impl.ISA.X86.Chain.Model.Start

/-!
  # The transactions of a block in the memory of the simple program on x86-64

  The structures btcutil.Tx lie behind the heap, as in the
  [program for RV64](../../../RV64/Chain/Model/Boxed.lean).

  Checked claims:
  * `boxed_near`: all inputs have small addresses.
  * `boxed_ready`: a function that writes the caches can start.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (BoxPart Fit access boxed first given guard)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {serve : Word → State → State} {parts : List (Word × Array (BitVec 8))} {n : Nat}
  {l : List (BitVec 8)} {x : Word}

/-- All inputs have small addresses. -/
theorem boxed_near (low : ∀ x, (given parts).I x → x.toNat < 0x10000000) (few : n ≤ 0x40000)
    (own : (boxed parts n l).I x) : x.toNat < 0x20000000 :=
  own.elim (fun own => (low x own).trans (by decide)) fun own => by
    have := own.2.1
    omega

/-- A function that writes the caches and other words outside the inputs can start. -/
theorem boxed_ready {r : Nat → Word} {rs : List (Word × Nat)} {depth cost : Nat}
    (fit : Fit (Pinned.sizes parts)) (mem : guard ∈ parts) (few : n ≤ 0x40000)
    (short : l.length = 64 * n) (forward : Forward r) (zero : r 46 = 0#64 ∧ r 47 = 0#64)
    (thread : r 14 = 0x0f000000#64)
    (stack : 0x20000000 + depth ≤ (r 4).toNat ∧ (r 4).toNat + 8 ≤ 0x30000000 ∧
      (r 4).toNat % 8 = 0)
    (writes : ∀ s ∈ rs, ∀ x, Hits s x → (r 4).toNat + 8 ≤ x.toNat ∧ x.toNat < 0x30000000 ∨
      0x1a000000 ≤ x.toNat ∧ x.toNat < 0x1c000000 ∧ ¬BoxPart n x ∨
      0x0f001000 ≤ x.toNat ∧ x.toNat < 0x10000000 ∧ ¬(given parts).I x)
    (apart : rs.Pairwise Apart) (room : cost ≤ 0x8000000) :
    Ready (program serve) (boxed parts n l) r (boxed parts n l).start rs [] depth cost := by
  have ready := RV64.Chain.Model.boxed_ready (serve := fun _ t => t) (l := l)
    (r := fun k => if k = 2 then r 4 else if k = 27 then 0x0f000000#64 else 0#64) fit mem few
    (show (0#64).toNat % 2 = 0 by decide) rfl (depth := depth)
    ⟨stack.1, le_trans (Nat.le_add_right _ _) stack.2.1, stack.2.2⟩
    (fun s mem x hit => (writes s mem x hit).imp_left fun ⟨low, high⟩ =>
      ⟨le_trans (Nat.le_add_right _ _) low, high⟩) apart room
  have world := ready.world
  have none : readLE (boxed parts n l).start (r 4) 8 = 0#64 := by
    refine (read_agree (heap := (boxed parts n l).start) (m := fun _ => 0) fun x hit => ?_).trans ?_
    · have hit : (x - r 4).toNat < 8 := hit
      have high : 0x20000000 ≤ x.toNat := by bv_omega
      refine (ite_eq_left (by omega)).trans ?_
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
    · simp [readLE]
  exact {
    link := by
      rw [none]
      change (0#64).toNat < 2 ^ 47
      decide
    high := stack.2.1
    clear := fun s mem x one two => by
      have one : (x - r 4).toNat < 8 := one
      rcases writes s mem x two with ⟨low, -⟩ | ⟨-, low, -⟩ | ⟨-, low, -⟩ <;> bv_omega
    forward := forward
    zero := zero
    thread := thread
    world := {
      still := world.still
      live := world.live
      plain := world.plain
      off := world.off
      stack := world.stack
      guard := (start_world (serve := serve) fit mem).guard
      guard_in := world.guard_in
      tidy := trivial }
    stack := { ready.stack with }
    able := fun s mem x hit => by
      refine ⟨⟨?_, (ready.able s mem x hit).1⟩, (ready.able s mem x hit).2⟩
      change x.toNat < 2 ^ 47
      rcases writes s mem x hit with ⟨-, high⟩ | ⟨-, high, -⟩ | ⟨-, high, -⟩ <;> omega
    held := ready.held
    shown := fun _ mem => by cases mem
    separate := ready.separate
    room := ready.room }

end BtcLean.Impl.ISA.X86.Chain.Model
