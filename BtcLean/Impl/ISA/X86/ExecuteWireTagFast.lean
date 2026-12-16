import BtcLean.Impl.ISA.X86.ExecuteWireTagAllocate

/-!
  # The x86-64 fast value encoder call

  Checked claims:
  * The writer saves the new buffer, reloads its measured size and both interface pairs.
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

/-- After the allocation, the actual saved length supplies both
bounds. The two retained interfaces accompany the new slice. -/
theorem wireTagFast
    (mapped : Mapped btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite m)
    (ex : UserSpan p.executable btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite.size)
    (read : UserSpan p.readable sp 264) (write : UserSpan p.writable sp 264)
    (link : UserSpan p.writable (sp - 8) 8) (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64BinaryWriteBase + 124, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryFastBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = readLE m (sp + 80) 8 ∧ t.regs 1 = readLE m (sp + 80) 8 ∧
      t.regs 7 = readLE m (sp + 232) 8 ∧ t.regs 6 = readLE m (sp + 240) 8 ∧
      t.regs 8 = readLE m (sp + 248) 8 ∧ t.regs 9 = readLE m (sp + 256) 8 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 192) (r 0)) (sp - 8)
        (btcdAMD64BinaryWriteBase + 177)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 0) (safe.storeField 192 8 (by decide))
  x86_block mapped
  simp (disch := decide) only [zeroAdd, top, DisjointRead.read_field]
  iterate 5 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨link, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
