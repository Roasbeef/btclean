import BtcLean.Impl.ISA.X86.ExecutePatternRoom

/-!
  # The saved pushEncoding result and actual memmove call

  Checked claims:
  * The checked stores save the output pointer, length and capacity.
  * The actual +325 link and append arguments reach runtime.memmove.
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

variable {bytes : List UInt8} {width total src : Word}

/-- The encoder saves its three result words above the call link. -/
def patternResults (m : Memory) (sp ptr total : Word) : Memory :=
  let m := storeLE 8 m (sp + 80) ptr
  let m := storeLE 8 m (sp + 72) total
  storeLE 8 m (sp + 64) total

/-- The only caller changes are the three result words at +64 through +87. -/
theorem patternResults_frame : Framed m (patternResults m sp ptr total) sp 88 := by
  unfold patternResults
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The three saves and reload of the original source pointer lead to
the linked move with the full byte count and the header skipped. -/
theorem patternCall (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (write : UserSpan p.writable sp 88) (read : UserSpan p.readable (sp + 104) 8)
    (top : r 4 = sp + 8) (count : r 3 = r 2) :
    CheckedArrives p ⟨btcdAMD64PushEncodingBase + 294, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemmoveBase ∧ t.regs 0 = r 0 + r 1 ∧
      t.regs 3 = readLE m (sp + 104) 8 ∧ t.regs 1 = r 7 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 8 (patternResults m sp (r 0) (r 2)) sp
        (btcdAMD64PushEncodingBase + 325)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have buf := mapped.afterStore 8 (r 0) (safe.storeField 80 8 (by decide))
  x86_block buf
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have cap := buf.afterStore 8 (r 2) (safe.storeField 72 8 (by decide))
  x86_block cap
  simp only [top, zeroAdd, count, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have size := cap.afterStore 8 (r 2) (safe.storeField 64 8 (by decide))
  x86_block size
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.sub_eq_add_neg, BitVec.reduceNeg, BitVec.add_zero]
  have gap : DisjointRead sp 88 (sp + 104) 8 := by
    intro i hi
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    change 88 ≤ (104 + i % 2 ^ 64) % 2 ^ 64
    omega
  exact ⟨read, by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, patternResults_frame _ _ gap, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
