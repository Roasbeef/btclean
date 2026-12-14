import BtcLean.Impl.ISA.X86.ExecuteHashNip

/-!
  # The x86-64 opcodeHash160 allocation request

  Checked claims:
  * After nipN returns successfully, the handler spills the popped
    slice and calls newobject with the descriptor at 0x9cfc40.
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

/-- The linked handler saves the three pop results and pushes
the continuation immediately following the allocation call. -/
def hashRequest (m : Memory) (sp ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 368) cap) (sp + 360) len)
    (sp + 376) ptr) (sp + 288) (btcdAMD64OpcodeHash160Base + 78)

/-- A nil error after nipN selects the normal allocation call. Its
descriptor address comes from the linked RIP-relative instruction. -/
theorem hashAllocate (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 m)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (safe : DisjointRead sp 448 btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (write : UserSpan p.writable sp 448)
    (top : r 4 = sp + 296) (ok : r 7 = 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeHash160Base + 42, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0x9cfc40 ∧ t.mem = hashRequest m sp (r 0) (r 3) (r 1)) := by
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have capacity := mapped.afterStore 8 (r 1) (safe.storeField 368 8 (by decide))
  x86_block capacity
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have length := capacity.afterStore 8 (r 3) (safe.storeField 360 8 (by decide))
  x86_block length
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have data := length.afterStore 8 (r 0) (safe.storeField 376 8 (by decide))
  x86_block data
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
