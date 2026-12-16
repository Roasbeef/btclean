import BtcLean.Impl.ISA.X86.ExecuteWireTagDone

/-!
  # The x86-64 driver calls SHA with the accumulated SHA state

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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The driver supplies the accumulated SHA state
and reaches the linked entry with the +182 continuation. -/
theorem wireSum
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (read : UserSpan p.readable (r 4 + 88) 8)
    (write : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 165, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaSumBase ∧ t.regs 4 = r 4 - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (r 4 + 88) 8 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0 ∧ t.regs 7 = 0 ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64DoubleHashRawBase + 182)) := by
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨read, write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
