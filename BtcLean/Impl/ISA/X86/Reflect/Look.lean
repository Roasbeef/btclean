import BtcLean.Impl.ISA.X86.Reflect.Seek

/-!
  # Reading an operand in a symbolic run on x86-64

  Checked claims:
  * A successful read is permitted. Its description fits the register or the
    bytes in memory.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide (reads user location)

/-- The upper or lower word of the cell at a place. -/
def Snapshot.half (s : Snapshot) (q : Place) : Half :=
  (s.cells.get q).half (Nat.ble 4 (q.offset % 8))

/-- The contents of `n` bits at an address. -/
def peek (t : Table) (shapes : List Shape) (s : Snapshot) (n : Nat) (v : Value) : Result Cell :=
  (find shapes v (n / 8) false).bind fun q => match n with
    | 64 => .ok (s.cells.get q)
    | 32 => .ok (.whole ((s.half q).load .zero))
    | 8 => ((s.half q).loadByte t .zero (q.offset % 8 % 4)).bind fun v => .ok (.whole v)
    | _ => .fail 23

/-- The contents of an operand of `n` bits. The high half of a register is part of its
contents. -/
def look (t : Table) (shapes : List Shape) (s : Snapshot) (n : Nat) (a : Operand) :
    Result Cell := match a with
  | .imm v => .ok (.whole (.addr 0 v.toNat))
  | .reg i => match Nat.ble 32 n || Nat.blt i 16 with
    | true => .ok (s.reg i)
    | false => .fail 22
  | a => (s.target t a).bind (peek t shapes s n)

/-- The register or the bytes in memory that an operand names. -/
def content (u : State) (n : Nat) : Operand → Word
  | .reg i => u.regs i
  | .imm v => v
  | a => readLE u.mem (location u a) (n / 8)

variable {t : Table} {A : Assignment} {p : Permissions} {shapes : List Shape} {s : Snapshot}
  {u : State} {q : Place} {v : Value} {c : Cell} {x : Word} {a : Operand} {n : Nat}
  {write : Bool}

/-- The word at a place. -/
theorem half_word {base off : Nat} {r : Shape} (held : s.Holds t A shapes u)
    (valid : Place.Inside shapes base off 4 write q r) (part : q.offset % 4 = 0) :
    ∃ y, (s.half q).Holds t A y ∧
      readLE u.mem (r.start A + BitVec.ofNat 64 q.offset) 4 = y.setWidth 64 := by
  refine ⟨_, Cell.half_holds (Cells.get_holds held.cells (by decide) valid) _, ?_⟩
  rw [Cells.read_around valid, Cell.read_half _ _ (Nat.mod_lt _ (by decide)) (by omega)]
  rfl

/-- The byte at a place. -/
theorem half_byte {base off : Nat} {r : Shape} (held : s.Holds t A shapes u)
    (valid : Place.Inside shapes base off 1 write q r) :
    ∃ y, (s.half q).Holds t A y ∧ readLE u.mem (r.start A + BitVec.ofNat 64 q.offset) 1 =
      (y >>> (8 * (q.offset % 8 % 4)) &&& 0xff).setWidth 64 := by
  refine ⟨_, Cell.half_holds (Cells.get_holds held.cells (by decide) valid) _, ?_⟩
  rw [Cells.read_around valid, Cell.read_byte _ _ (Nat.mod_lt _ (by decide))]
  rfl

/-- The eight bytes at a place. -/
theorem whole_word {base off : Nat} {r : Shape} (held : s.Holds t A shapes u)
    (valid : Place.Inside shapes base off 8 write q r) (part : q.offset % 8 = 0) :
    (s.cells.get q).Holds t A (readLE u.mem (r.start A + BitVec.ofNat 64 q.offset) 8) := by
  have := Cells.get_holds held.cells (by decide) valid
  rwa [Cells.read_around valid, part, BitVec.add_zero]

/-- The description fits the bytes in memory, and the program may read them. -/
theorem peek_holds (layout : Layout A (user p) shapes) (held : s.Holds t A shapes u)
    (fits : v.Holds t A x) (h : peek t shapes s n v = .ok c) :
    c.Holds t A (readLE u.mem x (n / 8)) ∧ RV64.Span (reads p) x (n / 8) := by
  obtain ⟨q, place, h⟩ := Result.of_bind h
  obtain ⟨_, _, r, valid, at_, part, may, _⟩ := find_holds layout fits place
  refine ⟨?_, may⟩
  subst at_
  split at h
  · cases h
    exact whole_word held valid part
  · cases h
    obtain ⟨y, fits, eq⟩ := half_word held valid part
    exact Half.load_holds (m := .zero) fits eq
  · obtain ⟨w, one, h⟩ := Result.of_bind h
    cases h
    obtain ⟨y, fits, eq⟩ := half_byte held valid
    exact Half.loadByte_holds (m := .zero) fits one eq
  · contradiction

/-- The bits of a register or of memory that an instruction reads. -/
theorem look_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (h : look t shapes s n a = .ok c) :
    c.Holds t A (content u n a) ∧ Wide.Reaches (reads p) u (n / 8) a ∧
      Wide.read u n a = (content u n a).setWidth n := by
  unfold look at h
  split at h
  · cases h
    exact ⟨literal (t := t) _, trivial, rfl⟩
  · rename_i i
    split at h
    · rename_i low
      cases h
      refine ⟨held.regs i, trivial, ite_eq_right ?_⟩
      rw [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at low
      omega
    · contradiction
  · obtain ⟨v, one, h⟩ := Result.of_bind h
    obtain ⟨fits, may⟩ := peek_holds layout held (target_holds ready held one) h
    cases a with
    | reg i => contradiction
    | imm v => contradiction
    | rip d => exact ⟨fits, may, rfl⟩
    | mem f b i k d => exact ⟨fits, may, rfl⟩

end BtcLean.Impl.ISA.X86.Reflect
