import BtcLean.Impl.ISA.X86.ExecutePatternAllocate

/-!
  # The direct signature header in pushEncoding

  Checked claims:
  * The checked stores write exactly one direct byte.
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

/-- At the common append instruction the caller has reloaded the
payload length and the capacity and written the complete header. -/
def HeaderAt (r : Nat → Word) (fs sp ptr len cap width : Word) (mem : Memory) (t : State) : Prop :=
  t.pc = btcdAMD64PushEncodingBase + 247 ∧
  t.regs 0 = ptr ∧ t.regs 1 = width ∧ t.regs 2 = cap ∧ t.regs 7 = len ∧
  t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
  t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = mem

/-- The linked direct writer reaches the append instruction
with both caller words restored from their saved slots. -/
theorem patternShort
    (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (write : UserSpan p.writable ptr 1) (read : UserSpan p.readable sp 120)
    (away : DisjointRead ptr 1 sp 120)
    (top : r 4 = sp + 8) (result : r 0 = ptr) :
    CheckedArrives p ⟨btcdAMD64PushEncodingBase + 229, r, f, m, fs⟩
      (HeaderAt r fs sp ptr (readLE m (sp + 112) 8) (readLE m (sp + 56) 8) 1
        (storeLE 1 m ptr (readLE m (sp + 112) 8))) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, result, BitVec.add_assoc, BitVec.reduceAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), write, ?_⟩
  have next := mapped.afterStore 1 (readLE m (sp + 112) 8) safe
  x86_block next 247
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have cap : readLE (storeLE 1 m ptr (readLE m (sp + 112) 8))
      (sp + 56) 8 = readLE m (sp + 56) 8 :=
    (away.field 56 8 (by decide)).read_store _ _
  exact ⟨Spend.xSlot read (by decide), (ex.2 247 (by decide +kernel)).1, _, .refl,
    rfl, result, rfl, cap, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
