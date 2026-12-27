import BtcLean.Impl.ISA.X86.Reflect.Stretch

/-!
  # A comparison and a branch between checked stretches on x86-64

  The checker does not follow a branch on an unknown number. The caller knows
  the number, and gives the flags of the comparison in front of the branch.

  Checked claims:

  * the comparison and the branch lead to the target that the flags select
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The address behind a branch with the given outcome. -/
def branchTarget (pc : Nat) (d : Word) : Bool → Nat
  | true => (pc + d.toNat) % 0x10000000000000000
  | false => pc

variable {G : Setting} {A : Assignment} {p : Permissions} {lib : Library} {s next : Snapshot}
  {u : State} {op : Wide.Instruction} {len k cc : Nat} {d : Word} {f : Flags} {c : Bool}

/-- One instruction at the address of a description. -/
private theorem one_step {pc : Nat} (fits : G.Fits A p u.mem) (at_ : u.pc = BitVec.ofNat 64 pc)
    (next : fetch G.code pc = some (op, len)) (ok : Wide.Allowed p len u op) {v : State}
    (done : Wide.execute op len u = some v) (low : v.pc.toNat < 2 ^ 47) :
    Wide.Step p u v := by
  obtain ⟨fetched, pos, short, start, finish⟩ := fetch_holds fits.loaded.mapped next
  have span := loaded_span fits.loaded start finish
  rw [← at_] at fetched span
  exact .inr ⟨op, len, fetched, pos, short, span, ok, done, low⟩

/-- A comparison and a branch lead to the target that the flags select. -/
theorem Setting.branch (fits : G.Fits A p u.mem) (held : s.Holds G.table A G.shapes u)
    (one : fetch G.code s.pc = some (op, len)) (ok : Wide.Allowed p len u op)
    (done : Wide.execute op len u =
      some { u with pc := u.pc + BitVec.ofNat 64 len, flags := f })
    (two : fetch G.code (s.pc + len) = some (.jcc cc d, k)) (test : f.test cc = some c)
    (low : s.pc + len < 2 ^ 47 ∧ next.pc < 2 ^ 47)
    (at_ : branchTarget (s.pc + len + k) d c = next.pc) (same : s.fitsData next = true)
    (flags : Marks.fits .none next.flags = true) :
    Wide.Leads p lib u fun v => next.Holds G.table A G.shapes v ∧ v.mem = u.mem := by
  have pc : u.pc + BitVec.ofNat 64 len = BitVec.ofNat 64 (s.pc + len) := by
    rw [held.pc, BitVec.ofNat_add]
  have small {n : Nat} (h : n < 2 ^ 47) : (BitVec.ofNat 64 n).toNat < 2 ^ 47 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  have first := one_step fits held.pc one ok done (by
    dsimp only
    rw [pc]
    exact small low.1)
  have goal : (if c then BitVec.ofNat 64 (s.pc + len) + BitVec.ofNat 64 k + d
      else BitVec.ofNat 64 (s.pc + len) + BitVec.ofNat 64 k) = BitVec.ofNat 64 next.pc := by
    rw [← at_, ← BitVec.ofNat_add]
    cases c with
    | false => rfl
    | true =>
      apply BitVec.eq_of_toNat_eq
      simp [branchTarget]
  have second := one_step (u := { u with pc := u.pc + BitVec.ofNat 64 len, flags := f })
    (v := { u with pc := BitVec.ofNat 64 next.pc, flags := f }) fits pc two trivial (by
      change Option.map _ (f.test cc) = _
      rw [test]
      dsimp only [Option.map]
      rw [pc, goal]) (small low.2)
  obtain ⟨regs, cells⟩ := Snapshot.fitsData_holds same held.regs held.cells
  exact .step first (.step second (.done
    ⟨⟨rfl, regs, Marks.fits_holds flags trivial, cells, held.segment⟩, rfl⟩))

end BtcLean.Impl.ISA.X86.Reflect
