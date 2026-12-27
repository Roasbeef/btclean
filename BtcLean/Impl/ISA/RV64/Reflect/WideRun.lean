import BtcLean.Impl.ISA.RV64.Reflect.CodeLoaded
import BtcLean.Impl.ISA.RV64.Reflect.WideFetch
import BtcLean.Impl.ISA.RV64.Reflect.WideStep
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # Symbolic runs on the wide RV64 machine

  Such a run computes with known numbers, so it follows loops with a counter.
  It calls no library function.

  Checked claims:
  * A successful symbolic run describes the machine run.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Reflect
open Wide (Frozen)

/-- One instruction. -/
def wideAdvance (t : Table) (shapes : List Shape) (c : CodeNumeral) (s : Snapshot) :
    Result Snapshot := match (s.pc % 2).beq 0 with
  | true => match c.fetch s.pc with
    | some (op, width) => baseStep t shapes op width s
    | none => match c.fetchExtra s.pc with
      | some (op, width) => shiftStep t op width s
      | none => .fail 17
  | false => .fail 16

/-- A given number of instructions. -/
def wideRun (t : Table) (shapes : List Shape) (c : CodeNumeral) : Nat → Snapshot → Result Snapshot
  | 0, s => .ok s
  | n + 1, s => (wideAdvance t shapes c s).bind (wideRun t shapes c n)

variable {t : Table} {A : Assignment} {p : Permissions} {lib : Library} {shapes : List Shape}
  {c : CodeNumeral} {n : Nat} {s s' : Snapshot} {u : State}

private theorem wideAdvance_holds (ready : t.Ready) (layout : Layout A p shapes)
    (loaded : c.Loaded p u.mem) (held : s.Holds t A shapes u)
    (h : wideAdvance t shapes c s = .ok s') :
    ∃ v, Wide.Step p u v ∧ s'.Holds t A shapes v := by
  unfold wideAdvance at h
  split at h
  · rename_i even
    have even := Nat.eq_of_beq_eq_true even
    have align : u.pc.toNat % 2 = 0 := by
      rw [held.pc, BitVec.toNat_ofNat]
      omega
    have size : c.bytes.size = c.size := by simp [CodeNumeral.bytes]
    have span := loaded.executable
    rw [size] at span
    have part {width : Nat} (low : c.base ≤ s.pc) (high : s.pc + width ≤ c.base + c.size) :
        Span p.executable u.pc width := by
      have part := span.field (s.pc - c.base) width (by omega)
      rwa [← BitVec.ofNat_add, show c.base + (s.pc - c.base) = s.pc by omega, ← held.pc] at part
    split at h
    · rename_i op width dec
      obtain ⟨allowed, next⟩ := baseStep_holds ready layout held h
      obtain ⟨fetched, low, high⟩ := CodeNumeral.fetch_holds loaded.mapped dec u.regs
      rw [← held.pc] at fetched
      exact ⟨_, .inl ⟨align, op, width, fetched, part low high, allowed, rfl⟩, next⟩
    · split at h
      · rename_i op width dec
        obtain ⟨allowed, next⟩ := shiftStep_holds (p := p) held h
        obtain ⟨fetched, low, high⟩ := CodeNumeral.fetchExtra_holds loaded.mapped dec u.regs
        rw [← held.pc] at fetched
        exact ⟨_, .inr ⟨align, op, width, fetched, part low high, allowed, rfl⟩, next⟩
      · contradiction
  · contradiction

/-- The code stays loaded. -/
theorem CodeNumeral.Loaded.frozen {m heap : Btcd.RiscV.Memory} (loaded : c.Loaded p m)
    (same : Frozen p m heap) : c.Loaded p heap :=
  ⟨fun i lt => (same _ (p.protectedCode _ (loaded.executable.2 i lt))).trans
    (loaded.mapped i lt), loaded.executable⟩

/-- A successful symbolic run describes the machine run. -/
theorem wideRun_holds (ready : t.Ready) (layout : Layout A p shapes) (loaded : c.Loaded p u.mem)
    (held : s.Holds t A shapes u) (h : wideRun t shapes c n s = .ok s') :
    Wide.Leads p lib u fun v => s'.Holds t A shapes v ∧ Frozen p u.mem v.mem := by
  induction n generalizing s u with
  | zero =>
    cases h
    exact .done ⟨held, .refl⟩
  | succ n ih =>
    obtain ⟨r, first, rest⟩ := Result.of_bind h
    obtain ⟨v, one, next⟩ := wideAdvance_holds ready layout loaded held first
    have same : Frozen p u.mem v.mem := fun _ => one.frame
    exact .step one ((ih (loaded.frozen same) next rest).mono fun w ⟨last, same'⟩ =>
      ⟨last, same.trans same'⟩)

end BtcLean.Impl.ISA.RV64.Reflect
