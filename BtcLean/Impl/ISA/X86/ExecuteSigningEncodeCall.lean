import BtcLean.Impl.ISA.X86.ExecuteSigningEncodeSave

/-!
  # The linked transaction-encoding call

  Checked claims:
  * The callback reads its two captures, saves the four-byte
    method and enters the encoder with protocol zero and base encoding.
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

/-- The callback stores the measured method and then pushes the
continuation immediately following its call to BtcEncode. -/
def encodeCallMemory (m : Memory) (sp : Word) (tag : BitVec 32) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 56) (tag.zeroExtend 64)) sp
    (btcdAMD64CalcSignatureHashFuncBase + 60)

/-- The actual receiver comes from the closure. The writer moves
from AX and BX to BX and CX, and DI and SI select the base encoding. -/
theorem encodeCall
    (mapped : Mapped btcdAMD64CalcSignatureHashFuncBase btcdAMD64CalcSignatureHashFunc m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashFuncBase
      btcdAMD64CalcSignatureHashFunc.size)
    (write : UserSpan p.writable sp 96)
    (read : UserSpan p.readable (r 2) 20)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashFuncBase + 28, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (r 2 + 8) 8 ∧ t.regs 3 = r 0 ∧ t.regs 1 = r 3 ∧
      t.regs 7 = 0 ∧ t.regs 6 = 1 ∧
      t.mem = encodeCallMemory m sp ((readLE m (r 2 + 16) 4).truncate 32)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot write (by decide), ?_⟩
  have img := mapped.afterStore 4 (((readLE m (r 2 + 16) 4).truncate 32).zeroExtend 64)
    (safe.storeField 56 4 (by decide))
  x86_block img
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
