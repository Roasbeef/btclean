import BtcLean.Impl.ISA.Secp.Reduce

/-!
  # Checks for the functions that convert numbers and bytes

  Checked claims:
  * An equation between bit vectors gives the statement about the function.
-/

namespace BtcLean.Impl.ISA.Secp

set_option exponentiation.threshold 520

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape

variable {F : Calls} {e : Extract} {last : Nat}

private theorem room {xs : List Word} (h : xs.length = 4) : limbs 64 xs < 2 ^ 320 :=
  Nat.lt_trans (scalar_lt h) (by decide)

private theorem tight_lt {xs : List Word} (h : Within xs tight) : limbs 52 xs < 2 ^ 320 :=
  Nat.lt_of_le_of_lt (limbs_le h) (by decide)

/-- A checked function reads an element from 32 bytes. -/
theorem ReadsElement.of_check (numbers : e.numbered 4 last = true) (five : e.outs.length = 5)
    (final : ∀ args w, Trace F e last args w → wide 52 (e.outs.map (·.of w)) =
        wide 64 [swap (w 3), swap (w 2), swap (w 1), swap (w 0)] ∧
      Within (e.outs.map (·.of w)) tight) : ReadsElement (e.eval F) := by
  intro a ha
  have trace := Extract.trace (F := F) (e := e) (args := a) (last := last) (by rwa [ha])
  obtain ⟨value, bound⟩ := final a _ trace
  have result := trace.result
  rw [Extract.result, five] at result
  rw [row, result]
  refine ⟨bound, ?_⟩
  rw [bigEndian_arguments trace ha, ← wide_value (room rfl), ← value]
  exact (wide_value (tight_lt bound)).symm

/-- A checked function writes the 32 bytes of an element. -/
theorem WritesElement.of_check {x y z t : Operand} (numbers : e.numbered 5 last = true)
    (outs : e.outs = [x, y, z, t])
    (final : ∀ args w, Trace F e last args w → Within [w 0, w 1, w 2, w 3, w 4] tight →
      wide 64 [swap (t.of w), swap (z.of w), swap (y.of w), swap (x.of w)] =
        wide 52 [w 0, w 1, w 2, w 3, w 4]) : WritesElement (e.eval F) := by
  intro a ha
  have trace := Extract.trace (F := F) (e := e) (args := a) (last := last)
    (by rwa [show a.length = 5 from ha.length_eq])
  generalize wordOf F a e.ops = w at trace
  have eq : a = [w 0, w 1, w 2, w 3, w 4] := by
    rw [arguments trace, show a.length = 5 from ha.length_eq]
    rfl
  have value := final a w trace (eq ▸ ha)
  have result := trace.result
  rw [Extract.result, outs] at result
  rw [row, show (4 : Nat) = [x, y, z, t].length from rfl, result, bigEndian]
  change limbs 64 [swap (t.of w), swap (z.of w), swap (y.of w), swap (x.of w)] = _
  rw [← wide_value (room rfl), value, wide_value (tight_lt (eq ▸ ha)), element, eq]

/-- A checked function writes the 32 bytes of a number. -/
theorem WritesScalar.of_check {x y z t : Operand} (numbers : e.numbered 4 last = true)
    (outs : e.outs = [x, y, z, t])
    (final : ∀ args w, Trace F e last args w →
      wide 64 [swap (t.of w), swap (z.of w), swap (y.of w), swap (x.of w)] =
        wide 64 [w 0, w 1, w 2, w 3]) : WritesScalar (e.eval F) := by
  intro a ha
  have trace := Extract.trace (F := F) (e := e) (args := a) (last := last) (by rwa [ha])
  generalize wordOf F a e.ops = w at trace
  have eq : a = [w 0, w 1, w 2, w 3] := by
    rw [arguments trace, ha]
    rfl
  have value := final a w trace
  have result := trace.result
  rw [Extract.result, outs] at result
  rw [row, show (4 : Nat) = [x, y, z, t].length from rfl, result, bigEndian]
  change limbs 64 [swap (t.of w), swap (z.of w), swap (y.of w), swap (x.of w)] = _
  rw [← wide_value (room rfl), value, wide_value (room rfl), scalar, eq]

end BtcLean.Impl.ISA.Secp
