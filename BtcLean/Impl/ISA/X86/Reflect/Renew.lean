import BtcLean.Impl.ISA.Reflect.Renew
import BtcLean.Impl.ISA.X86.Reflect.Stretch

/-!
  # The next iteration of a checked loop on x86-64

  A computation compares the state after the body of a loop with the state at
  its head. The words and addresses of the head take their new values.

  Checked claims:

  * after a successful comparison, the state after the body fits the head with
    the new words and addresses
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Reflect

variable {t : Table} {A : Assignment} {shift : List Nat} {news : List Expr} {skip : Nat}
  {fresh : Nat → BitVec 32} {u : State} {last next : Snapshot}

/-- Translate a state for the old iteration. The memory range `skip` is left out. -/
def Snapshot.pull (shift : List Nat) (news : List Expr) (skip : Nat) (s : Snapshot) :
    Option Snapshot :=
  match pullAll (Cell.pull shift news) s.regs, s.cells.pull shift news skip with
  | some regs, some cells => some ⟨s.pc, regs, .none, cells⟩
  | _, _ => none

/-- Compare the state after the body of a loop with the next state at its head. The program
counters are not compared, and the flags at the head have to be unknown. -/
def Setting.renews (G : Setting) (shift : List Nat) (news : List Expr) (skip : Nat)
    (last next : Snapshot) : Bool :=
  G.table.opens news.length && Nat.blt news.length capacity && (nth 0 0 shift).beq 0 &&
    (nth 0 1 shift).beq 0 && stays shift skip G.shapes && Marks.fits .none next.flags &&
    match next.pull shift news skip with
    | some s => last.fitsData s
    | none => false

/-- The state after the body fits the head for the new words and addresses. The caller
describes the contents of the range that changes in each iteration. -/
theorem Setting.renews_holds {G : Setting} (h : G.renews shift news skip last next = true)
    (regs : last.Registers G.table A u.regs) (cells : last.cells.Holds G.table A G.shapes u.mem)
    (segment : u.fsBase = A.base 1)
    (new : ∀ s, G.shapes[skip]? = some s → ∀ j, 8 * j < s.size →
      (nth Cells.unknown j (nth [] skip next.cells)).Holds G.table
        (A.renew G.table shift news fresh)
        (readLE (s.view (A.renew G.table shift news fresh) u.mem) (BitVec.ofNat 64 (8 * j)) 8))
    (pc : u.pc = BitVec.ofNat 64 next.pc) :
    next.Holds G.table (A.renew G.table shift news fresh) G.shapes u := by
  simp only [renews, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨opens, room⟩, first⟩, fs⟩, keep⟩, flags⟩, fit⟩ := h
  have room := Nat.blt_eq.mp room
  have first := Nat.eq_of_beq_eq_true first
  have fs := Nat.eq_of_beq_eq_true fs
  split at fit
  · rename_i s pulled
    obtain ⟨regs, cells⟩ := Snapshot.fitsData_holds fit regs cells
    unfold Snapshot.pull at pulled
    split at pulled
    · rename_i r c regs' cells'
      cases pulled
      refine ⟨pc, fun i => ?_, Marks.fits_holds flags trivial,
        Cells.pull_holds opens room first keep cells' cells new, ?_⟩
      · have old := regs i
        change (nth Cells.unknown i next.regs).Holds _ _ _
        change (nth Cells.unknown i r).Holds _ _ _ at old
        rcases pullAll_nth Cells.unknown regs' i with value | top
        · exact Cell.pull_holds opens room first value old
        · rw [top]
          trivial
      · change _ = A.base 1 + BitVec.ofNat 64 (nth 0 1 shift)
        rw [fs, segment]
        exact (BitVec.add_zero _).symm
    · contradiction
  · contradiction

end BtcLean.Impl.ISA.X86.Reflect
