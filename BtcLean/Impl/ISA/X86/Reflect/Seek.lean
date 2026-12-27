import BtcLean.Impl.ISA.Reflect.PlaceInside
import BtcLean.Impl.ISA.Reflect.Storage
import BtcLean.Impl.ISA.X86.Reflect.SnapshotHolds
import BtcLean.Impl.ISA.X86.Reflect.Number
import BtcLean.Impl.ISA.X86.Wide.Access

/-!
  # Memory operands of a symbolic run on x86-64

  The address of an operand needs no alignment. Its offset inside a range is a
  multiple of the size of the access, so that it lies in one cell.

  Checked claims:
  * The symbolic address is the address on the machine.
  * A successful search gives a range that permits the access.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Wide (reads writes user location)

/-- Search the ranges for an access of `width` bytes at an offset from a base. -/
def seek (base off width : Nat) (write : Bool) : Nat → List Shape → Result Place
  | _, [] => .fail 6
  | i, s :: rest => match s.base.beq base && Nat.ble s.offset off &&
      Nat.ble (off + width) (s.offset + s.size) with
    | true => match ((off - s.offset) % width).beq 0 && (s.writable || !write) with
      | true => .ok ⟨i, off - s.offset⟩
      | false => .fail 7
    | false => seek base off width write (i + 1) rest

/-- The place of an access to an address. -/
def find (shapes : List Shape) (v : Value) (width : Nat) (write : Bool) : Result Place :=
  match v with
  | .addr b off => seek b off width write 0 shapes
  | _ => .fail 8

namespace Snapshot

/-- The base register and the segment of an operand. -/
def origin (s : Snapshot) : Bool → Option Nat → Result Value
  | false, none => .ok (.addr 0 0)
  | false, some b => .ok (s.val b)
  | true, none => .ok (.addr 1 0)
  | true, some _ => .fail 28

/-- The scaled index of an operand. -/
def index (t : Table) (s : Snapshot) (k : Nat) : Option Nat → Result Value
  | none => .ok (.addr 0 0)
  | some i => scaled t k (s.val i)

/-- The address of an operand in memory. The program counter is the address of the next
instruction. -/
def target (t : Table) (s : Snapshot) : Operand → Result Value
  | .rip d => .ok (.addr 0 ((s.pc + d.toNat) % 0x10000000000000000))
  | .mem f b i k d => (s.origin f b).bind fun x => (s.index t k i).bind fun y =>
      (Value.plus t x y).bind fun z => Value.plus t z (.addr 0 d.toNat)
  | _ => .fail 29

end Snapshot

variable {t : Table} {A : Assignment} {p : Permissions} {shapes : List Shape} {s : Snapshot}
  {u : State} {q : Place} {v : Value} {x : Word} {a : Operand} {width : Nat} {write : Bool}

/-- A successful search returns a place inside a range. -/
theorem seek_inside {base off width : Nat} {write : Bool} {all : List Shape} {q : Place} :
    ∀ {i : Nat} {shapes : List Shape}, (∀ j, shapes[j]? = all[i + j]?) →
      seek base off width write i shapes = .ok q →
        (∃ s, Place.Inside all base off width write q s) ∧ q.offset % width = 0
  | _, [], _, h => by contradiction
  | i, s :: rest, same, h => by
    unfold seek at h
    split at h
    · rename_i inside
      split at h
      · rename_i fine
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at inside fine
        have low := Nat.ble_eq.mp inside.1.2
        have high := Nat.ble_eq.mp inside.2
        exact ⟨⟨s, by have := same 0; simpa using this.symm, Nat.eq_of_beq_eq_true inside.1.1,
          by dsimp only; omega, by dsimp only; omega,
          fun w => fine.2.resolve_right (by rw [w]; decide)⟩, Nat.eq_of_beq_eq_true fine.1⟩
      · contradiction
    · exact seek_inside (fun j => by
        have := same (j + 1)
        rwa [List.getElem?_cons_succ, show i + (j + 1) = i + 1 + j by omega] at this) h

/-- The place of an access inside a range, with its address and its permissions. -/
theorem find_holds (layout : Layout A (user p) shapes) (fits : v.Holds t A x)
    (h : find shapes v width write = .ok q) : ∃ base off r,
      Place.Inside shapes base off width write q r ∧
        x = r.start A + BitVec.ofNat 64 q.offset ∧ q.offset % width = 0 ∧
        Span (reads p) x width ∧ (write = true → Span (writes p) x width) := by
  unfold find at h
  split at h
  · rename_i b off
    obtain ⟨⟨r, valid⟩, part⟩ := seek_inside (all := shapes) (by simp) h
    have at_ : x = r.start A + BitVec.ofNat 64 q.offset := by
      rw [Value.Holds] at fits
      rw [fits, Shape.start, valid.base, BitVec.add_assoc, ← BitVec.ofNat_add, ← valid.offset]
    have own := layout.fits _ _ valid.range
    refine ⟨b, off, r, valid, at_, part, ?_, fun w => ?_⟩
    · rw [at_]
      exact own.readable.field _ _ valid.bound
    · rw [at_]
      exact (own.writable (valid.writable w)).field _ _ valid.bound
  · contradiction

/-- The symbolic address is the address on the machine. -/
theorem target_holds (ready : t.Ready) (held : s.Holds t A shapes u)
    (h : s.target t a = .ok v) : v.Holds t A (location u a) := by
  unfold Snapshot.target at h
  split at h
  · cases h
    refine known ?_
    rw [location, held.pc]
    apply BitVec.eq_of_toNat_eq
    simp
  · rename_i f b i k d
    obtain ⟨y, one, h⟩ := Result.of_bind h
    obtain ⟨z, two, h⟩ := Result.of_bind h
    obtain ⟨w, three, h⟩ := Result.of_bind h
    refine Value.plus_holds ready h (Value.plus_holds ready three ?_ ?_) (literal d)
    · unfold Snapshot.origin at one
      split at one
      · cases one
        exact known (by rfl)
      · cases one
        simpa using Snapshot.val_holds held _
      · cases one
        rw [Value.Holds, ← held.segment]
        simp
      · contradiction
    · unfold Snapshot.index at two
      split at two
      · cases two
        exact known (by simp)
      · exact scaled_holds two (Snapshot.val_holds held _)
  · contradiction

end BtcLean.Impl.ISA.X86.Reflect
