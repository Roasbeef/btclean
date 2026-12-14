import BtcLean.Impl.ISA.X86.ExecuteDigestReturn

/-!
  # Installing HASH160 in the x86-64 heap result

  Checked claims:
  * The handler reloads its actual allocated pointer.
  * Two vector stores install the twenty-byte result before the
    main-stack capacity test.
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

/-- The checked opcodeHash160 continuation reads the saved allocation
pointer and copies the complete result from its own stack. -/
theorem installHash (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 m)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (read : UserSpan p.readable sp 448) (write : UserSpan p.writable ptr 20)
    (apart : DisjointRead ptr 20 sp 448)
    (top : r 4 = sp + 296) (saved : readLE m (sp + 384#64) 8 = ptr) :
    CheckedArrives p ⟨btcdAMD64OpcodeHash160Base + 103, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeHash160Base + 129 ∧ t.regs 4 = sp + 296 ∧ t.regs 1 = ptr ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = digestTransfer m (sp + 296) ptr) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd, saved]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), ?_, ?_⟩
  · simpa using write.field 0 16 (by decide)
  have atStart := safe.storeField 0 8 (by decide)
  have a := mapped.afterStore 8 (readLE m (sp + 296#64) 8) atStart
  have b := a.afterStore 8 (readLE m (sp + 304#64) 8) (safe.storeField 8 8 (by decide))
  x86_block b
  have first := apart.storeField 0 8 (by decide)
  rw [BitVec.add_zero] at first
  simp only [zeroAdd, BitVec.reduceAdd]
  have last := apart.storeField 8 8 (by decide)
  rw [(last.field 300 8 (by decide)).read_store, (last.field 308 8 (by decide)).read_store,
    (first.field 300 8 (by decide)).read_store,
    (first.field 308 8 (by decide)).read_store]
  refine ⟨Spend.xSlot read (by decide), write.field 4 16 (by decide),
    ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  simp only [digestTransfer, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

end BtcLean.Impl.ISA.X86.Execute
