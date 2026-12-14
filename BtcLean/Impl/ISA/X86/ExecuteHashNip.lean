import BtcLean.Impl.ISA.X86.ExecuteHashStep
import BtcLean.Impl.ISA.X86.ExecuteNip

/-!
  # Entering the x86-64 opcodeHash160 helper

  Checked claims:
  * The linked guard check and call on the engine's main stack
    request the top item and save the original continuation.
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

/-- The hash handler saves its caller BP, its engine and the
continuation immediately after the nipN call. -/
def hashStores (m : Memory) (sp bp vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 392) bp) (sp + 440) vm) (sp + 288)
    (btcdAMD64OpcodeHash160Base + 42)

/-- After checking its stack guard, opcodeHash160 calls nipN on
the engine's main stack with index zero. -/
theorem hashNip (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 m)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (safe : DisjointRead sp 448 btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (write : UserSpan p.writable sp 448)
    (read : UserSpan p.readable vm 440)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 400).toNat)
    (top : r 4 = sp + 400) (recv : r 6 = vm) :
    CheckedArrives p ⟨btcdAMD64OpcodeHash160Base, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = sp + 392 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 0 ∧ t.mem = hashStores m sp (r 5) vm) := by
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 392 8 (by decide))
  x86_block saved
  simp only [zeroAdd, recv, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have receiver := saved.afterStore 8 vm (safe.storeField 440 8 (by decide))
  x86_block receiver
  simp only [zeroAdd, recv, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
