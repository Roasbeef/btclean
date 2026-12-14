import BtcLean.Impl.ISA.X86.ExecuteCheckSigStart

/-!
  # The x86-64 CHECKSIG call for the signature

  Checked claims:
  * With no error from the public key pop, all three header words
    are saved and the signature pop uses the same receiver.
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

/-- The first pop supplies the public key. The handler saves its
pointer, length and capacity before requesting the signature. -/
def savePublicKey (m : Memory) (sp ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 688) cap)
    (sp + 656) len) (sp + 712) ptr)
    (sp + 288) (btcdAMD64OpcodeCheckSigBase + 113)

/-- The nil error from the first call reaches the second nipN
request on the saved receiver with index zero. -/
theorem checkSecond
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (safe : DisjointRead sp 1400 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (read : UserSpan p.readable sp 1400)
    (top : r 4 = sp + 296) (ok : r 7 = 0)
    (stack : readLE m (sp + 1008) 8 = vm + 288) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 61, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 0 ∧ t.mem = savePublicKey m sp (r 0) (r 3) (r 1)) := by
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have cap := mapped.afterStore 8 (r 1) (safe.storeField 688 8 (by decide))
  x86_block cap
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have length := cap.afterStore 8 (r 3) (safe.storeField 656 8 (by decide))
  x86_block length
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have pointer := length.afterStore 8 (r 0) (safe.storeField 712 8 (by decide))
  x86_block pointer
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · dsimp only
    decide
  · simp (disch := decide) only [DisjointRead.read_field]
    exact stack

end BtcLean.Impl.ISA.X86.Execute
