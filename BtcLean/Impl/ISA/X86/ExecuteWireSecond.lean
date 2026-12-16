import BtcLean.Impl.ISA.X86.ExecuteWireSum

/-!
  # The x86-64 driver calls SHA with the returned digest slice

  Checked claims:
  * The linked call and pushed return word preserve the current driver frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

/-- The driver supplies the returned digest slice
and reaches the linked entry with the +187 continuation. -/
theorem wireSecond
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (write : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 182, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Sha256Base ∧ t.regs 4 = r 4 - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64DoubleHashRawBase + 187)) := by
  x86_block mapped
  exact ⟨write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
