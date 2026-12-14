import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.ExecutePushStore

/-!
  # Entry to the x86-64 btcd DupN loop

  The caller passes one as the signed count. The helper saves
  its base pointer, receiver and count before looking at the
  original top slot.

  Checked claims:
  * The guard and sign tests pass and the first iteration starts.
  * The three spills and the loop counter leave the return link intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The helper saves the incoming BP and spills two copies of the count. -/
def dupSpills (m : Memory) (sp vm bp : Word) : Memory :=
  storeLE 4 (storeLE 4 (storeLE 8 (storeLE 8 m (sp + 120) bp)
    (sp + 136) (vm + 288)) (sp + 144) 1) (sp + 68) 1

/-- The helper changes no memory outside its own frame and argument area. -/
theorem dupSpills_framed (m : Memory) (sp vm bp : Word) :
    Framed m (dupSpills m sp vm bp) sp 148 := by
  unfold dupSpills
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The linked helper checks its stack guard and starts the first
iteration with both the requested and remaining count equal to one. -/
theorem dupEnter (mapped : Mapped btcdAMD64DupNBase btcdAMD64DupN m)
    (ex : UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size)
    (safe : DisjointRead sp 148 btcdAMD64DupNBase btcdAMD64DupN.size)
    (write : UserSpan p.writable sp 148)
    (top : r 4 = sp + 128)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 128).toNat)
    (recv : r 0 = vm + 288) (one : r 3 = 1) :
    CheckedArrives p ⟨btcdAMD64DupNBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DupNBase + 123 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 120 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 1 ∧ t.regs 1 = 1 ∧
      t.mem = dupSpills m sp vm (r 5)) := by
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 120 8 (by decide))
  x86_block saved
  simp only [one, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  rw [ite_eq_right (by decide)]
  x86_block saved
  simp only [recv, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have receiver := saved.afterStore 8 (vm + 288) (safe.storeField 136 8 (by decide))
  x86_block receiver
  simp only [one, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have count := receiver.afterStore 4 1 (safe.storeField 144 4 (by decide))
  x86_block count
  x86_block count
  rw [one, ite_eq_right (by decide)]
  x86_block count
  simp only [zeroAdd, one]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, recv, one, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
