import BtcLean.Impl.ISA.X86.ExecutePatternShort

/-!
  # The PUSHDATA2 signature header in pushEncoding

  Checked claims:
  * The checked stores write exactly the opcode and the two length bytes.
  * The two stack reads recover the original count and capacity.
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

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The linked PUSHDATA2 writer reaches the append instruction
with both caller words restored from their saved slots. -/
theorem patternWide
    (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (write : UserSpan p.writable ptr 3) (read : UserSpan p.readable sp 120)
    (away : DisjointRead ptr 3 sp 120)
    (top : r 4 = sp + 8) (result : r 0 = ptr) :
    CheckedArrives p ⟨btcdAMD64PushEncodingBase + 83, r, f, m, fs⟩
      (HeaderAt r fs sp ptr (readLE m (sp + 112) 8) (readLE m (sp + 56) 8) 3
        (storeLE 2 (storeLE 1 m ptr 77) (ptr + 1) (readLE m (sp + 112) 8))) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, result, addZero]
  have first : DisjointRead ptr 1 sp 120 := by simpa using away.storeField 0 1 (by decide)
  have clean : DisjointRead ptr 1 btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size := by
    simpa using safe.storeField 0 1 (by decide)
  refine ⟨by simpa using write.field 0 1 (by decide), ?_⟩
  have one := mapped.afterStore 1 77 clean
  x86_block one
  simp only [top, zeroAdd, result, BitVec.add_assoc, BitVec.reduceAdd]
  have len : readLE (storeLE 1 m ptr 77) (sp + 112) 8 = readLE m (sp + 112) 8 :=
    (first.field 112 8 (by decide)).read_store _ _
  erw [len]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have next := one.afterStore 2 (readLE m (sp + 112) 8)
    (safe.storeField 1 2 (by decide))
  x86_block next
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have cap : readLE (storeLE 2 (storeLE 1 m ptr 77) (ptr + 1) (readLE m (sp + 112) 8))
      (sp + 56) 8 = readLE m (sp + 56) 8 :=
    (((away.storeField 1 2 (by decide)).field 56 8 (by decide)).read_store _ _).trans
      ((first.field 56 8 (by decide)).read_store _ _)
  exact ⟨Spend.xSlot read (by decide), (ex.2 247 (by decide +kernel)).1, _, .refl,
    rfl, result, rfl, cap, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
