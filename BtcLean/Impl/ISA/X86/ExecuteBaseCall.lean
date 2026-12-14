import BtcLean.Impl.ISA.X86.ExecuteBaseRecord

/-!
  # The linked parser calls in the x86-64 verifier

  Checked claims:
  * Each caller places its record in its own frame before entering the next method.
  * Both checked calls save the actual linked return addresses.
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

/-- NewBaseSigVerifier selects its 112-byte record without writing memory. -/
theorem selectBaseRecord
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (top : r 4 = sp + 80) :
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase + 96, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewBaseSigVerifierBase + 104 ∧ t.regs 2 = sp + 360 ∧
      VerifierRegs r t.regs ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped 104
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The linked CALL to ParseBaseSigVerifier changes only RSP and its link word. -/
theorem invokeBaseParser
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808) (top : r 4 = sp + 80) :
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase + 138, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase ∧ t.regs 4 = sp + 72 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
      t.mem = storeLE 8 m (sp + 72) (btcdAMD64NewBaseSigVerifierBase + 143)) := by
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ParseBaseSigVerifier selects its 112-byte record without writing memory. -/
theorem selectParserRecord
    (mapped : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 74, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 79 ∧ t.regs 2 = sp + 80 ∧
      VerifierRegs r t.regs ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped 79
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The linked CALL to ParseBaseSigAndPubkey changes only RSP and its link word. -/
theorem invokeByteParser
    (mapped : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 113, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigAndPubkeyBase ∧ t.regs 4 = sp + 0 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
      t.mem = storeLE 8 m (sp + 0) (btcdAMD64ParseBaseSigVerifierBase + 118)) := by
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
