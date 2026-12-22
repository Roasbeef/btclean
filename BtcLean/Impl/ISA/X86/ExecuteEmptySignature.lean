import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.ExecuteCheckSigLegacy

/-!
  # The x86-64 empty-signature branch

  The legacy checks read the original flags and witness state. The
  zero signature length then selects the direct false-result path.

  Checked claims:
  * The handler calls the key encoding check with the original key.
  * An empty signature bypasses the signature constructor and parser.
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

/-- With no witness context, an empty signature reaches the direct
false-result branch with the original receiver and frame. -/
theorem selectEmptySignature {bits : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp + 296) (engine : r 9 = vm)
    (access : UserSpan p.readable vm 440)
    (program : readLE m (vm + 392) 8 = 0) (flags : readLE m (vm + 0) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 20 = false)
    (taproot : readLE m (vm + 424) 8 = 0) (empty : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 154, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 2743 ∧
      t.regs 4 = sp + 296 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = vm ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [program, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [flags, ite_eq_left (by simpa using clear)]
  x86_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [taproot, ite_eq_right (by decide)]
  x86_block mapped
  rw [ite_eq_left (by simpa using empty)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, engine, rfl⟩

/-- The direct call reloads the public key from its three spill
slots and pushes the return link to the nil test. -/
theorem callEmptyEncoding
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp + 296) (read : UserSpan p.readable sp 1400)
    (write : UserSpan p.writable sp 1400) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2743, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckPubKeyEncodingBase ∧ t.regs 4 = sp + 288 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 9 ∧ t.regs 3 = readLE m (sp + 712) 8 ∧
      t.regs 1 = readLE m (sp + 656) 8 ∧ t.regs 7 = readLE m (sp + 688) 8 ∧
      t.mem = storeLE 8 m (sp + 288) (btcdAMD64OpcodeCheckSigBase + 2775)) := by
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot write (by decide), by dsimp only; decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
