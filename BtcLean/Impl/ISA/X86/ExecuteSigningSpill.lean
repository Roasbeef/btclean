import BtcLean.Impl.ISA.X86.ExecuteSigningStart

/-!
  # Legacy hash method and transaction arguments

  Checked claims:
  * The method occupies four bytes. The receiver and selected input occupy eight each.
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

/-- The three argument spills after the script pointer. -/
def signingSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 4 m (sp + 280) (r 7)
  let m := storeLE 8 m (sp + 288) (r 6)
  storeLE 8 m (sp + 296) (r 8)

/-- The three linked spills keep all arguments ready for the mode test. -/
theorem signingSpill
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable sp 304) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 34, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 57 ∧ t.mem = signingSpills m sp r ∧
      t.regs = r ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m0 := mapped.afterStore 4 (r 7) (safe.storeField 280 4 (by decide))
  x86_block m0
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := m0.afterStore 8 (r 6) (safe.storeField 288 8 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
