import BtcLean.Impl.ISA.X86.ExecuteWireTagSave

/-!
  # The linked uint32 size call

  Checked claims:
  * The actual type pointer and value address enter the helper with its +85 link.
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

/-- The two interface words become the size helper arguments.
The caller pushes its return address below the local frame. -/
theorem wireTagSize
    (mapped : Mapped btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite m)
    (ex : UserSpan p.executable btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite.size)
    (write : UserSpan p.writable (sp - 8) 8) (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64BinaryWriteBase + 74, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryDataSizeBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 6 ∧ t.regs 3 = r 8 ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64BinaryWriteBase + 85)) := by
  x86_block mapped
  rw [top]
  exact ⟨write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
