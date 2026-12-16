import BtcLean.Impl.ISA.X86.ExecuteSigningAssert

/-!
  # The driver's call through the closure

  Checked claims:
  * The checked success path reloads the closure, linked method
    and digest argument before pushing the +165 return address.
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

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The miss continuation rejoins the common call path. The callback
target is read from the actual closure. The two interface arguments
are the returned table in AX and the digest reloaded into BX. -/
theorem driverCallback
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (read : UserSpan p.readable sp 160)
    (write : UserSpan p.writable sp 8)
    (closure : UserSpan p.readable ptr 8)
    (top : r 4 = sp + 8)
    (arg : readLE m (sp + 152) 8 = ptr)
    (code : readLE m ptr 8 = btcdAMD64CalcSignatureHashFuncBase) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 140, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashFuncBase ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 2 = ptr ∧ t.regs 3 = readLE m (sp + 96) 8 ∧
      t.mem = storeLE 8 m sp (btcdAMD64DoubleHashRawBase + 165)) := by
  x86_block mapped
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero, zeroAdd]
  erw [arg, addZero, code]
  exact ⟨Spend.xSlot read (by decide), closure, Spend.xSlot read (by decide),
    write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
