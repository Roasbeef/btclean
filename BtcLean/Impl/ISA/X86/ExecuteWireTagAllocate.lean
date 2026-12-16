import BtcLean.Impl.ISA.X86.ExecuteWireTagResult

/-!
  # The x86-64 method buffer request

  Checked claims:
  * Length four and a nil data pointer select the fresh slice request with both bounds four.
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

/-- The nonzero size and empty slice take the allocation path.
The writer records the actual length and supplies both equal bounds. -/
theorem wireTagAllocate
    (mapped : Mapped btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite m)
    (ex : UserSpan p.executable btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite.size)
    (write : UserSpan p.writable sp 88)
    (link : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (size : r 0 = 4) (nil : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64BinaryWriteBase + 85, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64ByteTypeBase ∧ t.regs 3 = 4 ∧ t.regs 1 = 4 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 80) 4) (sp - 8) (btcdAMD64BinaryWriteBase + 124)) := by
  have safe := missesText write ex
  x86_block mapped
  rw [size, ite_eq_right (by decide)]
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, size]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 4 (safe.storeField 80 8 (by decide))
  x86_block mapped
  simp only [size, top]
  exact ⟨link, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
