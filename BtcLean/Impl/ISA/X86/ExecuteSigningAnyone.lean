import BtcLean.Impl.ISA.X86.ExecuteSigningSequenceStep

/-!
  # Reading the full hash method

  Checked claims:
  * The high bit chooses the slice update or unchanged table.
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

/-- The checked bit test branches on bit seven of the
original four-byte method. -/
theorem signingAnyone {method : UInt8}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 304)
    (kind : (readLE m (sp + 280) 4).truncate 32 = method.toBitVec.zeroExtend 32) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 521, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase +
        (if Script.Sighash.anyoneCanPay method.toUInt32 then 534 else 593) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.mem = m) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [kind]
  have bit : ((method.toBitVec.zeroExtend 32).zeroExtend 64).getLsbD 7 =
      Script.Sighash.anyoneCanPay method.toUInt32 := by
    simp only [Script.Sighash.anyoneCanPay, bne]
    clear kind top
    bv_decide
  rw [bit]
  cases Script.Sighash.anyoneCanPay method.toUInt32
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(ex.2 593 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨(ex.2 534 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
