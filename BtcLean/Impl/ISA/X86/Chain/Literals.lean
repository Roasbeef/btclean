import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # String literals of Core on x86-64

  The linker puts string literals next to each other without alignment.

  Checked claims:
  * `Literals.frozen`: the bytes stay the same as long as only writable bytes
    change.
  * `Literals.text`: a string literal is a text for the string constructor.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Given TextAt part_slice shown_slice textCheck)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The bytes of the literals are in readable memory that is never written. -/
structure Literals (p : Permissions) (a : Word) (bytes : Array (BitVec 8)) (m : Memory) :
    Prop where
  /-- The range. -/
  given : Given (user p) 1 (a, bytes.size)
  /-- Its bytes are those of the binary. -/
  mapped : Mapped a bytes m

variable {p : Permissions} {a b : Word} {bytes : Array (BitVec 8)} {m heap : Memory}

/-- The literals stay the same. -/
theorem Literals.frozen (h : Literals p a bytes m) (keep : Frozen (user p) m heap) :
    Literals p a bytes heap :=
  ⟨h.given, fun i lt => (h.given.byte keep lt).trans (h.mapped i lt)⟩

/-- The literal at the offset `o` with `n` bytes. -/
theorem Literals.text (h : Literals p a bytes m) (o n : Nat) (check : textCheck bytes o n = true)
    (at_ : b = a + BitVec.ofNat 64 o) (nonzero : b ≠ 0#64) (wrap : b.toNat + n + 1 < 2 ^ 64) :
    TextAt (user p) b n m := by
  subst at_
  simp only [textCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, beq_iff_eq] at check
  obtain ⟨⟨fit, nonzeros⟩, stop⟩ := check
  have byte (i : Nat) (le : i ≤ n) : m (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      bytes[o + i]! := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.mapped (o + i) (by omega)
  refine ⟨⟨shown_slice h.given.shown (by omega), h.given.fixed.part (part_slice (by omega))⟩,
    nonzero, wrap, fun i lt => ?_, ?_⟩
  · rw [byte i (by omega), getElem!_pos bytes (o + i) (by omega)]
    have := nonzeros i lt
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at this
  · rw [byte n le_rfl, getElem!_pos bytes (o + n) fit]
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at stop

end BtcLean.Impl.ISA.X86.Chain
