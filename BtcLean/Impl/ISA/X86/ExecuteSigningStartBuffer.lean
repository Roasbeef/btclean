import BtcLean.Impl.ISA.X86.ExecuteSigningStartHash

/-!
  # The hash driver's result area

  Checked claims:
  * The two checked vector stores clear the caller's 32 bytes.
  * The allocation call names the digest descriptor and pushes +54.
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

/-- The driver's two vector stores set the bytes immediately above
its return word to zero before entering the allocator. -/
def hashResultMemory (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (clearPair (clearPair m sp 120) sp 136) sp (btcdAMD64DoubleHashRawBase + 54)

/-- The zero stores and CALL leave the saved closure and link intact
and reach the allocator with the concrete digest type. -/
theorem startHashBuffer
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (write : UserSpan p.writable sp 160)
    (top : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 26, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = btcdAMD64ShaDigestTypeBase ∧
      t.mem = hashResultMemory m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have low := (mapped.afterStore 8 0 (safe.storeField 120 8 (by decide))).afterStore
    8 0 (safe.storeField 128 8 (by decide))
  x86_block low
  simp only [lo, hi, zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have high := (low.afterStore 8 0 (safe.storeField 136 8 (by decide))).afterStore
    8 0 (safe.storeField 144 8 (by decide))
  x86_block high
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, lo, hi, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
