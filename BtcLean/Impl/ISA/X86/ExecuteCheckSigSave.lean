import BtcLean.Impl.ISA.X86.ExecuteCheckSigNext

/-!
  # Saving the signature on the x86-64 legacy path

  Checked claims:
  * The linked second return saves the original signature in three slots.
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

/-- The length, capacity and pointer spill to separate slots in the opcode frame. -/
def saveSignature (m : Memory) (sp ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 664) cap) (sp + 704) ptr) (sp + 648) len

/-- The three stores stay in the portion of the frame reserved for the two slices. -/
theorem saveSignature_framed (m : Memory) (sp ptr len cap : Word) :
    Framed m (saveSignature m sp ptr len cap) (sp + 648) 64 := by
  intro a n gap
  unfold saveSignature
  rw [DisjointRead.read_store, DisjointRead.read_store, DisjointRead.read_store]
  · simpa [BitVec.add_assoc] using gap.storeField 16 8 (by decide)
  · simpa [BitVec.add_assoc] using gap.storeField 56 8 (by decide)
  · simpa using gap.storeField 0 8 (by decide)

/-- The linked handler saves all three signature words and reloads the caller's VM. -/
theorem saveCheckSig (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (read : UserSpan p.readable sp 1400)
    (top : r 4 = sp + 296) (ok : r 7 = 0)
    (engine : readLE m (sp + 1392) 8 = vm) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 113, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 154 ∧
      t.regs 4 = sp + 296 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = vm ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.mem = saveSignature m sp (r 0) (r 3) (r 1)) := by
  have safe := missesText write ex
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have cap := mapped.afterStore 8 (r 1) (safe.storeField 664 8 (by decide))
  x86_block cap
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have data := cap.afterStore 8 (r 0) (safe.storeField 704 8 (by decide))
  x86_block data
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have length := data.afterStore 8 (r 3) (safe.storeField 648 8 (by decide))
  x86_block length 154
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl,
    ?_, rfl, rfl, rfl, rfl⟩
  · dsimp only
    decide
  · simp (disch := decide) only [DisjointRead.read_field]
    exact engine

end BtcLean.Impl.ISA.X86.Execute
