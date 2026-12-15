import BtcLean.Impl.ISA.X86.ExecutePatternReturn

/-!
  # The two actual slices passed to findAndDelete

  Checked claims:
  * The returned pattern moves to the second argument and the saved
    program is restored as the first, with an actual +77 link.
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

variable {bytes : List UInt8} {width total src : Word}

/-- The actual +48 continuation copies all three pattern registers,
reloads the locking program and pushes its next return address. -/
theorem patternFind (mapped : Mapped btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature m)
    (ex : UserSpan p.executable btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature.size)
    (read : UserSpan p.readable sp 96) (write : UserSpan p.writable sp 8)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64RemoveSignatureBase + 48, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (sp + 72) 8 ∧ t.regs 3 = readLE m (sp + 80) 8 ∧
      t.regs 1 = readLE m (sp + 88) 8 ∧ t.regs 7 = r 0 ∧ t.regs 6 = r 3 ∧ t.regs 8 = r 1 ∧
      t.mem = storeLE 8 m sp (btcdAMD64RemoveSignatureBase + 77)) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.sub_eq_add_neg,
    BitVec.reduceNeg, BitVec.add_zero]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), write, by dsimp only; decide, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
