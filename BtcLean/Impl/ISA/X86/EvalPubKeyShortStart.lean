import BtcLean.Impl.ISA.X86.EvalPubKeyDerKeep

/-!
  # Beginning the two x86-64 DER padding scans

  Both integers have at least one significant byte. The second
  scan starts after the left copy clears the overflow marker.

  Checked claims:
  * The checked branches reach their respective first byte tests.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word}

/-- The left scan tests the first payload byte when the length is positive. -/
theorem startFirst (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (count : r 2 ≠ 0) :
    CheckedArrives p ⟨base + 271, r, f, m, fs⟩ (fun t =>
      t.pc = base + 302 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  rw [ite_eq_left (by simpa using count)]
  exact ⟨(ex.2 302 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The right scan starts after the overflow marker has been cleared. -/
theorem startSecond (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (count : r 6 ≠ 0) :
    CheckedArrives p ⟨base + 750, r, f, m, fs⟩ (fun t =>
      t.pc = base + 350 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = put r 1 0) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  rw [ite_eq_left (by simpa using count)]
  exact ⟨(ex.2 350 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
