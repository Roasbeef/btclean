import BtcLean.Impl.ISA.X86.ExecuteCloneRet

/-!
  # Restoring the transaction to the signing frame

  Checked claims:
  * The eight checked stores at +148 install the returned fields
    in the temporary message before the working copy.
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

/-- The signing caller writes the version and lock time at four bytes
and the two table headers as three full words each. -/
def signingLocal (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 4 m (sp + 144) (r 0)
  let m := storeLE 8 m (sp + 152) (r 3)
  let m := storeLE 8 m (sp + 160) (r 1)
  let m := storeLE 8 m (sp + 168) (r 7)
  let m := storeLE 8 m (sp + 176) (r 6)
  let m := storeLE 8 m (sp + 184) (r 8)
  let m := storeLE 8 m (sp + 192) (r 9)
  storeLE 4 m (sp + 200) (r 10)

/-- The actual copy return is followed by eight stores within the
caller frame, preserving the registers while saving the message. -/
theorem signingStore
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable sp 304) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 148, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 211 ∧ t.regs = r ∧
      t.fsBase = fs ∧ t.mem = signingLocal m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 4 (r 0) (safe.storeField 144 4 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (r 3) (safe.storeField 152 8 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 (r 1) (safe.storeField 160 8 (by decide))
  x86_block m3
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m4 := m3.afterStore 8 (r 7) (safe.storeField 168 8 (by decide))
  x86_block m4
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m5 := m4.afterStore 8 (r 6) (safe.storeField 176 8 (by decide))
  x86_block m5
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m6 := m5.afterStore 8 (r 8) (safe.storeField 184 8 (by decide))
  x86_block m6
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m7 := m6.afterStore 8 (r 9) (safe.storeField 192 8 (by decide))
  x86_block m7 211
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), (ex.2 211 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
