import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.ExecuteSigningResult

/-!
  # The callback and working transaction pointer

  Checked claims:
  * The checked stores capture the executable callback address,
    the working header address and the saved result pointer.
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

/-- The first three closure stores precede the method load. -/
def signingClosure (m : Memory) (sp out : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 232) out)
    (sp + 208) btcdAMD64CalcSignatureHashFuncBase) (sp + 216) (sp + 72)

/-- The returned result buffer and two closure fields are written
at their measured stack locations, retaining the frame and thread registers. -/
theorem signingCapture
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable sp 304) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 605, r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64CalcSignatureHashBase + 641 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = signingClosure m sp (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have save := mapped.afterStore 8 (r 0) (safe.storeField 232 8 (by decide))
  x86_block save
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have code := save.afterStore 8 btcdAMD64CalcSignatureHashFuncBase
    (safe.storeField 208 8 (by decide))
  x86_block code
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), (ex.2 641 (by decide +kernel)).1,
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
