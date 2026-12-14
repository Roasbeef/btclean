import BtcLean.Impl.ISA.X86.ExecuteCheckSigLoop
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The linked call to the x86-64 base signature verifier

  Checked claims:
  * The nil witness-program pointer selects the second clear loop.
  * The key header and signature registers become the actual
    newBaseSigVerifier arguments, followed by the original engine.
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

/-- Checking the absent witness program again enters the second clear loop. -/
theorem nextVerifier (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp + 296) (engine : r 9 = vm)
    (access : UserSpan p.readable vm 440) (program : readLE m (vm + 392) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 512, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 1935 ∧ SignatureRegs r t.regs ∧
      t.fsBase = fs ∧ t.regs 2 = sp + 1024 ∧ t.regs 10 = 4 ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [program, ite_eq_left (by decide)]
  x86_block mapped 1935
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨by dsimp only; decide, _, .refl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The three reloads and the CALL forward both slice headers
and leave the return link at the entry stack pointer. -/
theorem callBaseVerifier (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (read : UserSpan p.readable sp 1400)
    (top : r 4 = sp + 296) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 1972, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewBaseSigVerifierBase ∧
      t.regs 4 = sp + 288 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 0 = readLE m (sp + 712) 8 ∧ t.regs 3 = readLE m (sp + 656) 8 ∧
      t.regs 1 = readLE m (sp + 688) 8 ∧
      t.regs 7 = r 0 ∧ t.regs 6 = r 3 ∧ t.regs 8 = r 1 ∧
      t.mem = storeLE 8 m (sp + 288) (btcdAMD64OpcodeCheckSigBase + 2010)) := by
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot write (by decide), by dsimp only; decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
