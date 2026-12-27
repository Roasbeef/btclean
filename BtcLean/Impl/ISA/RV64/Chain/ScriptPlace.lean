import BtcLean.Impl.ISA.RV64.Chain.Objects.ScriptAt

/-!
# The place of a script's bytes

A script object has up to 28 bytes inside and otherwise a pointer to a block.
Functions that walk over a script read the size and the pointer in each round.

Checked claims:

* `ScriptPlaced.kept`: the object gives the same place after changes of other bytes.
* `ScriptAt.place`: a script has a place with its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {s : Word} {bytes : List UInt8} {m heap : Memory}

/-- The object at `a` gives the number `n` of bytes and their address `s`. -/
def ScriptPlaced (a s : Word) (n : Nat) (m : Memory) : Prop :=
  (readLE m (a + 28#64) 4 = BitVec.ofNat 64 n ∧ n ≤ 28 ∧ a = s) ∨
    readLE m (a + 28#64) 4 = BitVec.ofNat 64 (n + 29) ∧ readLE m a 8 = s

/-- The object is never written. -/
theorem ScriptPlaced.kept {a : Word} {n : Nat} (h : ScriptPlaced a s n m)
    (object : Given p 8 (a, 32)) (same : Frozen p m heap) : ScriptPlaced a s n heap := by
  have size := object.field same 28 4 (by decide)
  have first := object.first same 8 (by decide)
  rw [word] at size
  unfold ScriptPlaced at h ⊢
  rwa [size, first]

/-- The place of a script. -/
theorem ScriptAt.place {a : Word} (h : ScriptAt p a bytes m) :
    ∃ s, BytesAt p s bytes m ∧ ScriptPlaced a s bytes.length m := by
  obtain ⟨s, stored, text⟩ := h.stored
  exact ⟨s, text, stored⟩

end BtcLean.Impl.ISA.RV64.Chain
