import BtcLean.Impl.ISA.X86.ExecuteSigningEncodeCall

/-!
  # The encoder frame

  Checked claims:
  * The measured stack test, saved BP and cleared local
    precede the transaction and writer argument saves.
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

/-- BP and the low eight bytes of the zero vector occupy
the two words immediately below the encoder return link. -/
def serializerStartMem (m : Memory) (sp bp : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 152) bp) (sp + 144) 0

/-- The linked guard uses the incoming stack minus 32 bytes.
The two opening stores preserve every encoder argument. -/
theorem serializerStart
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 200)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 128).toNat)
    (top : r 4 = sp + 160) (lo : r 46 = 0) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 36 ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 152 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = 0 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧
      t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧
      t.mem = serializerStartMem m sp (r 5)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 152 8 (by decide))
  x86_block saved
  simp only [lo, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, lo, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
