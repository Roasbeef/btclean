import BtcLean.Impl.ISA.X86.ExecuteSerializerVersionCall

/-!
  # The base-encoding decision

  Checked claims:
  * The writer returns no error and the saved format is one,
    so the caller skips the witness check.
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

/-- The nil error and the actual base encoding clear AX instead
of scanning for a witness. The frame and memory remain intact. -/
theorem serializerBase
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable sp 184)
    (top : r 4 = sp) (ok : r 3 = 0)
    (mode : (readLE m (sp + 156) 4).truncate 32 = 1) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 139, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 195 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.mem = m) := by
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [mode, ite_eq_left (by decide)]
  x86_block mapped
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
