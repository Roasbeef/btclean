import BtcLean.Impl.ISA.X86.ExecuteHashSaved

/-!
  # The x86-64 call from opcodeHash160 to scriptcrypto.Hash160

  Checked claims:
  * The handler saves its fresh result pointer, reloads the
    popped input slice and enters the linked hash routine.
  * The CALL pushes the continuation at opcodeHash160 +103.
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

/-- The handler saves its output object before the CALL pushes a link. -/
def hashInvoke (m : Memory) (sp fresh : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 384) fresh) (sp + 288) (btcdAMD64OpcodeHash160Base + 103)

/-- The post-allocation path reloads all three original slice words
and calls scriptcrypto.Hash160 with that argument. -/
theorem invokeHash (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 m)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (write : UserSpan p.writable sp 448) (read : UserSpan p.readable sp 448)
    (top : r 4 = sp + 296)
    (src : readLE m (sp + 376) 8 = ptr)
    (size : readLE m (sp + 360) 8 = len)
    (cap : readLE m (sp + 368) 8 = capacity) :
    CheckedArrives p ⟨btcdAMD64OpcodeHash160Base + 78, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Hash160Base ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = ptr ∧ t.regs 3 = len ∧ t.regs 1 = capacity ∧ t.mem = hashInvoke m sp (r 0)) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have fresh := mapped.afterStore 8 (r 0) ((missesText write ex).storeField 384 8 (by decide))
  x86_block fresh
  simp (disch := decide) only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd, DisjointRead.read_field]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, src, size, cap, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
