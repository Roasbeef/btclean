import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.NarrowScript
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # A script that Core builds on its stack

  To count signature operations, Core builds a script object from the bytes of
  a push or of a witness item. Up to 28 bytes have their place inside the
  object. Longer contents have a block of `malloc`.

  Checked claims:
  * `TempScript.seen`: a function with its own stack may read the script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a d : Word} {bytes : List UInt8} {m : Memory}
  {S : Word × Nat}

/-- The script object at `a` with its contents at `d`. -/
structure TempScript (p : Permissions) (H : Heap (Data p)) (a : Word) (bytes : List UInt8)
    (d : Word) (m : Memory) : Prop where
  /-- The size, plus 29 for contents in a block. -/
  size : readLE m (a + 28#64) 4 =
    BitVec.ofNat 64 (if bytes.length ≤ 28 then bytes.length else bytes.length + 29)
  /-- The place of the contents. -/
  place : (bytes.length ≤ 28 ∧ d = a) ∨ 28 < bytes.length ∧ readLE m a 8 = d ∧
    Owned p.readable p.writable 1 (d, bytes.length) ∧ H.block m d bytes.length
  /-- The contents do not wrap around the address space. -/
  wrap : d.toNat + bytes.length < 2 ^ 64
  /-- The contents. -/
  same : Spells d bytes m

/-- A function whose stack is apart from the object and its block may read the
script. -/
theorem TempScript.seen (h : TempScript p H a bytes d m)
    (object : Owned p.readable p.writable 8 (a, 32)) (small : bytes.length < 2 ^ 31)
    (gap : Apart S (a, 32)) (away : 28 < bytes.length → Apart S (d, bytes.length)) :
    SeenAt p S a bytes m := by
  obtain ⟨size, place, wrap, same⟩ := h
  rcases place with ⟨short, rfl⟩ | ⟨long, ptr, own, _⟩
  · rw [ite_eq_left short] at size
    have text := shown_slice object.toShown (o := 0) (k := bytes.length) (by omega)
    rw [BitVec.add_zero] at text
    exact script_seen object.toShown gap small (.inl ⟨size, short, rfl⟩) text
      (gap.mono_right (.head (by omega))) wrap same
  · rw [ite_eq_right (by omega)] at size
    exact script_seen object.toShown gap small (.inr ⟨size, ptr⟩) own.toShown (away long) wrap same

end BtcLean.Impl.ISA.RV64.Chain
