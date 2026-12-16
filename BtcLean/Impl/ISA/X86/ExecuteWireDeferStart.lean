import BtcLean.Impl.ISA.X86.ExecuteWireDeferCall

/-!
  # The deferred x86-64 buffer return

  Checked claims:
  * The live guard permits the saved BP and the exact capture loads.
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

/-- The reached closure saves BP and loads its channel and slice
before writing the first word of the submitted element. -/
theorem wireDeferStart
    (mapped : Mapped btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer.size)
    (write : UserSpan p.writable sp 48)
    (read : UserSpan p.readable ptr 40)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 48).toNat)
    (top : r 4 = sp + 48) (closure : r 2 = ptr) :
    let saved := storeLE 8 m (sp + 40) (r 5)
    CheckedArrives p ⟨btcdAMD64TxEncodeDeferBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeDeferBase + 35 ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 40 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = readLE saved (ptr + 8) 8 ∧
      t.regs 6 = readLE saved (ptr + 24) 8 ∧ t.regs 7 = readLE saved (ptr + 32) 8 ∧
      t.mem = storeLE 8 saved (sp + 16) (readLE saved (ptr + 16) 8)) := by
  dsimp only
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 5) (safe.storeField 40 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero, closure]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot write (by decide),
    by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
