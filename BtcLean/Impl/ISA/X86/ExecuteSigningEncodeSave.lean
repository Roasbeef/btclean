import BtcLean.Impl.ISA.X86.ExecuteSigningCallback

/-!
  # The callback frame before serialization

  Checked claims:
  * The real stack test, push and two writer spills preserve
    the actual closure register, writer arguments and caller.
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

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The callback saves BP below its own link and the two interface
words in the incoming argument slots above the link. -/
def encodeSpills (m : Memory) (sp bp table obj : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 64) bp) (sp + 88) obj) (sp + 80) table

/-- The linked signing callback allocates its local frame and
saves the interface pair without clobbering its closure in DX. -/
theorem encodeSave
    (mapped : Mapped btcdAMD64CalcSignatureHashFuncBase btcdAMD64CalcSignatureHashFunc m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashFuncBase
      btcdAMD64CalcSignatureHashFunc.size)
    (write : UserSpan p.writable sp 96)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 72).toNat)
    (top : r 4 = sp + 72) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashFuncBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashFuncBase + 28 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 64 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 2 = r 2 ∧
      t.mem = encodeSpills m sp (r 5) (r 0) (r 3)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 64 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have receiver := saved.afterStore 8 (r 3) (safe.storeField 88 8 (by decide))
  x86_block receiver
  simp only [zeroAdd, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
