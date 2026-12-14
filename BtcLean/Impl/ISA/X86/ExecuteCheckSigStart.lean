import BtcLean.Impl.ISA.X86.ExecuteCheckSigStep
import BtcLean.Impl.ISA.X86.ExecuteNip

/-!
  # The x86-64 CHECKSIG frame and first stack call

  Checked claims:
  * The actual guard protects space for the local frame.
  * The first nipN call saves the +61 link and original receiver.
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

/-- The handler saves the caller BP and receiver, computes the
main stack address and pushes the first pop's return link. -/
def checkSaved (m : Memory) (sp vm bp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 1344) bp)
    (sp + 1392) vm) (sp + 1008) (vm + 288)) (sp + 288) (btcdAMD64OpcodeCheckSigBase + 61)

/-- The CHECKSIG prologue passes its stack check for the large local
frame, then requests the public key from stack.nipN with index zero. -/
theorem checkFirst
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (safe : DisjointRead sp 1400 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (read : UserSpan p.readable vm 440)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 424).toNat)
    (top : r 4 = sp + 1352) (recv : r 6 = vm) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = sp + 1344 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 0 ∧ t.mem = checkSaved m sp vm (r 5)) := by
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map1344 := mapped.afterStore 8 (r 5) (safe.storeField 1344 8 (by decide))
  x86_block map1344
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map1392 := map1344.afterStore 8 (r 6) (safe.storeField 1392 8 (by decide))
  x86_block map1392
  simp only [recv, zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [recv] at map1392
  have map1008 := map1392.afterStore 8 (vm + 288) (safe.storeField 1008 8 (by decide))
  x86_block map1008
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
