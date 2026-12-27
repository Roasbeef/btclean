import BtcLean.Impl.ISA.RV64.Reflect.CodeLoaded
import BtcLean.Impl.ISA.X86.Reflect.Fetch
import BtcLean.Impl.ISA.X86.Reflect.Step

/-!
  # Symbolic runs of x86-64 code

  Checked claims:
  * A successful symbolic run describes the machine run.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open Wide (user)

/-- One instruction. -/
def advance (t : Table) (shapes : List Shape) (c : CodeNumeral) (s : Snapshot) :
    Result Snapshot := match fetch c s.pc with
  | some (op, len) => (step t shapes op (s.goto (s.pc + len))).bind fun r =>
      match Nat.blt r.pc 0x800000000000 with
      | true => .ok r
      | false => .fail 17
  | none => .fail 16

/-- A given number of instructions. -/
def run (t : Table) (shapes : List Shape) (c : CodeNumeral) : Nat → Snapshot → Result Snapshot
  | 0, s => .ok s
  | n + 1, s => (advance t shapes c s).bind (run t shapes c n)

variable {t : Table} {A : Assignment} {p : Permissions} {lib : Library} {shapes : List Shape}
  {c : CodeNumeral} {n : Nat} {s s' : Snapshot} {u : State} {m heap : Memory}

/-- The code stays loaded. -/
theorem loaded_frozen (loaded : c.Loaded (user p) m) (same : Frozen (user p) m heap) :
    c.Loaded (user p) heap :=
  ⟨fun i lt => (same _ ((user p).protectedCode _ (loaded.executable.2 i lt))).trans
    (loaded.mapped i lt), loaded.executable⟩

/-- A part of the code is executable. -/
theorem loaded_span {pc len : Nat} (loaded : c.Loaded (user p) m) (low : c.base ≤ pc)
    (high : pc + len ≤ c.base + c.size) :
    Span (user p).executable (BitVec.ofNat 64 pc) len := by
  have size : c.bytes.size = c.size := by simp [CodeNumeral.bytes]
  have span := loaded.executable
  rw [size] at span
  have part := span.field (pc - c.base) len (by omega)
  rwa [← BitVec.ofNat_add, show c.base + (pc - c.base) = pc by omega] at part

private theorem advance_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (loaded : c.Loaded (user p) u.mem) (held : s.Holds t A shapes u)
    (h : advance t shapes c s = .ok s') :
    ∃ v, Wide.Step p u v ∧ s'.Holds t A shapes v := by
  unfold advance at h
  split at h
  · rename_i op len dec
    obtain ⟨r, one, h⟩ := Result.of_bind h
    split at h
    · rename_i low
      cases h
      obtain ⟨fetched, pos, short, start, finish⟩ := fetch_holds loaded.mapped dec
      have next : (s.goto (s.pc + len)).Holds t A shapes
          { u with pc := u.pc + BitVec.ofNat 64 len } :=
        Snapshot.goto_holds held (by rw [held.pc, BitVec.ofNat_add])
      obtain ⟨allowed, v, done, new⟩ := step_holds ready layout next one
      have span := loaded_span loaded start finish
      rw [← held.pc] at fetched span
      refine ⟨v, .inr ⟨op, len, fetched, pos, short, span, allowed, done, ?_⟩, new⟩
      have low := Nat.blt_eq.mp low
      rw [Wide.Canonical, new.pc, BitVec.toNat_ofNat]
      omega
    · contradiction
  · contradiction

/-- A successful symbolic run describes the machine run. -/
theorem run_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (loaded : c.Loaded (user p) u.mem) (held : s.Holds t A shapes u)
    (h : run t shapes c n s = .ok s') :
    Wide.Leads p lib u fun v => s'.Holds t A shapes v ∧ Frozen (user p) u.mem v.mem := by
  induction n generalizing s u with
  | zero =>
    cases h
    exact .done ⟨held, .refl⟩
  | succ n ih =>
    obtain ⟨r, first, rest⟩ := Result.of_bind h
    obtain ⟨v, one, next⟩ := advance_holds ready layout loaded held first
    have same : Frozen (user p) u.mem v.mem := fun _ => one.kept
    exact .step one ((ih (loaded_frozen loaded same) next rest).mono fun w ⟨last, same'⟩ =>
      ⟨last, same.trans same'⟩)

end BtcLean.Impl.ISA.X86.Reflect
