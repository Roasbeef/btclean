import BtcLean.Impl.ISA.X86.ExecuteSerializerOutputsTest

/-!
  # The x86-64 active output slot

  Checked claims:
  * The current output index is saved before dereferencing the table.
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

/-- The active cursor saves the actual index and preserves the table
and transaction registers for the immediately following loads. -/
theorem serializerOutputsSave
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (slot : UserSpan p.writable (sp + 80) 8) (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 616, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 621 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 80) (r 0)) := by
  x86_block mapped
  simp only [top, zeroAdd]
  exact ⟨slot, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
