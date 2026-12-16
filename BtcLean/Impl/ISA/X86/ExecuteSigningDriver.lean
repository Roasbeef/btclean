import BtcLean.Impl.ISA.X86.ExecuteSigningClosure

/-!
  # The callback method and hash writer call

  Checked claims:
  * The checked closure stores the original method. The call
    passes its address to the linked DoubleHashRaw entry.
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

/-- The fourth store captures the saved four-byte method. -/
def signingTag (m : Memory) (sp : Word) : Memory :=
  storeLE 4 m (sp + 224) (((readLE m (sp + 280) 4).truncate 32).zeroExtend 64)

/-- The method store completes the closure and the signing
call passes its address in AX with the actual +668 return word. -/
theorem signingDriver
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 304) (write : UserSpan p.writable sp 304)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 641, r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64DoubleHashRawBase ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = sp + 208 ∧
      t.mem = storeLE 8 (signingTag m sp) sp (btcdAMD64CalcSignatureHashBase + 668)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have img := mapped.afterStore 4 (((readLE m (sp + 280) 4).truncate 32).zeroExtend 64)
    (safe.storeField 224 4 (by decide))
  x86_block img
  simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
