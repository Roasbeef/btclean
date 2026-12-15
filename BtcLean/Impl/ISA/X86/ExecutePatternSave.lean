import BtcLean.Impl.ISA.X86.ExecuteRemovalPush

/-!
  # The x86-64 pushEncoding prologue

  Checked claims:
  * The checked helper guard and prologue save BP, the signature
    pointer and the complete signature length before classification.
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

/-- The pointer and count are saved above the actual caller link,
while the old BP lies immediately below that link. -/
def patternSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let saved := storeLE 8 m (sp + 88) (r 5)
  storeLE 8 (storeLE 8 saved (sp + 112) (r 3)) (sp + 104) (r 0)

/-- The checked guard and three real saves keep the original count
for the direct, PUSHDATA1 and PUSHDATA2 cases. -/
theorem patternSave
    (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (write : UserSpan p.writable sp 120)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 96).toNat)
    (top : r 4 = sp + 96) :
    CheckedArrives p ⟨btcdAMD64PushEncodingBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushEncodingBase + 28 ∧ t.mem = patternSaved m sp r ∧
      t.regs 3 = r 3 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 88 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have bp := mapped.afterStore 8 (r 5) (safe.storeField 88 8 (by decide))
  x86_block bp
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have count := bp.afterStore 8 (r 3) (safe.storeField 112 8 (by decide))
  x86_block count
  simp only [zeroAdd, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
