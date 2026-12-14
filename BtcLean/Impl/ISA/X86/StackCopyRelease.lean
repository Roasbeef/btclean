import BtcLean.Impl.ISA.X86.StackCopyGrowth

/-!
  # Releasing the old x86-64 stack array

  When the insertion position is the old end, the helper skips
  the second relocation loop. It releases the old allocation
  before publishing the new array.

  Checked claims:
  * The sized delete receives the old allocation and 24 times the depth.
  * Publication writes the begin, current end and doubled capacity.
-/
namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open Eval.Payload (GrowthRequest withBuffer bufferLive)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn beginPtr array limit : Word} {n count : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

/-- The copy helper and the reader use the same sized delete. -/
theorem deleteAddress (bias : Word) :
    bias + coreAMD64StackCopyBase + 0x33b8e0 =
      GetOp.deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) := by
  simp only [GetOp.deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem lastHeader (a : Word) (more : 0 < count) (bound : count ≤ 1000) :
    ((a + (word (24 * count) + -24) - a) >>> 3) <<< 3 =
      word (24 * count) + -24 := by
  rw [BitVec.add_comm a, BitVec.add_sub_cancel]
  cases count with
  | zero => omega
  | succ k =>
    have diff : word (24 * (k + 1)) + -24 = word (24 * k) := by
      rw [Nat.mul_succ, word, BitVec.ofNat_add, BitVec.add_assoc,
        show (24#64 + -24) = 0#64 by decide, BitVec.add_zero]
    rw [diff]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, word, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega

/-- With a full nonempty old stack the linked helper requests its
release by address and actual byte size, keeping the new pointers
and caller frame for the return path. -/
theorem releaseOld (mapped : Mapped base coreAMD64StackCopy m)
    (nonnull : beginPtr ≠ 0) (more : 0 < count) (bound : count ≤ 1000)
    (stack : UserSpan p.readable (r 7) 24) (write : UserSpan p.writable sp 8)
    (endAt : readLE m (r 7 + 16) 8 = beginPtr + word (24 * count))
    (held : Moving sp beginPtr (beginPtr + word (24 * count)) array
      (beginPtr + word (24 * count)) (array + word (24 * count)) r regs)
    (target : (base + 0x33b8e0).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 333, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x33b8e0 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 7 = beginPtr ∧ t.regs 6 = word (24 * count) ∧ t.regs 13 = r 7 ∧
      t.regs 14 = array + word (24 * (count + 1)) ∧ t.regs 15 = array ∧
      t.mem = storeLE 8 m sp (base + 433)) := by
  obtain ⟨rsp, bp, old, dst, last, start, _, _⟩ := held
  x86_block mapped
  rw [last, bp, ite_eq_left (by simp)]
  x86_block mapped
  rw [old, ite_eq_right (by simpa using nonnull)]
  x86_block mapped
  simp only [rsp, old, dst, zeroAdd, BitVec.add_sub_cancel, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot stack (by decide), write, target, _, .refl, rfl, rfl, rfl, rfl, ?_,
    dst, ?_, start, rfl⟩
  · change readLE m (r 7 + 16) 8 - beginPtr = word (24 * count)
    rw [endAt, BitVec.add_comm beginPtr, BitVec.add_sub_cancel]
  · change regs 15 + ((((beginPtr + (word (24 * count) + -24) - beginPtr) >>> 3)
      <<< 3) + 48) = _
    rw [start, lastHeader beginPtr more bound, ← Relocated.advanceSlot]
    simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    rfl

/-- After sized delete the helper writes the new array, end and
capacity. The next instruction starts the guard check. -/
theorem installMoved (mapped : Mapped base coreAMD64StackCopy m)
    (access : UserSpan p.readable sp 112) (output : UserSpan p.writable (r 7) 24)
    (rsp : regs 4 = sp + 8) (dst : regs 13 = r 7) (start : regs 15 = array)
    (finish : regs 14 = array + word (24 * (count + 1)))
    (capacity : readLE m (sp + 24#64) 8 = word (2 * count))
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 433, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 458 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 8 ∧
      Output.Header t.mem (r 7) array (array + word (24 * (count + 1)))
        (array + word (48 * count)) ∧ Framed m t.mem (r 7) 24) := by
  x86_block mapped
  simp only [dst, zeroAdd, addZero, rsp, BitVec.add_assoc, BitVec.reduceAdd]
  have front : UserSpan p.writable (r 7) 8 := by simpa using output.field 0 8 (by decide)
  have middle := Spend.xSlot (off := 8#64) (n := 8) output (by decide)
  have tail := Spend.xSlot (off := 16#64) (n := 8) output (by decide)
  refine ⟨Spend.xSlot access (by decide), front, ?_⟩
  rw [capacity, start]
  have a := Eval.mapStore (v := array) mapped ex front
  x86_block a
  simp only [dst, zeroAdd, finish]
  refine ⟨middle, ?_⟩
  have b := Eval.mapStore (v := array + word (24 * (count + 1))) a ex middle
  x86_block b
  simp only [dst, zeroAdd, start, addZero]
  refine ⟨tail, (ex.2 458 (by decide +kernel)).1, _, .refl, rfl, rfl, rsp, ?_, ?_⟩
  · dsimp only
    have value : (word (2 * count) + word (2 * count) <<< 1) <<< 3 = word (48 * count) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    rw [value]
    unfold Output.Header
    refine ⟨?_, ?_, Scan.read_eight ..⟩
    · conv => lhs; arg 2; rw [← BitVec.add_zero (r 7)]
      simp (disch := decide) only [DisjointRead.read_field]
      rw [BitVec.add_zero]
      exact Scan.read_eight ..
    · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight ..
  · dsimp only
    iterate 2 apply Framed.write (by decide)
    intro a j safe
    exact (Output.narrow safe (by decide : 8 ≤ 24)).read_store _ _

end BtcLean.Impl.ISA.X86.StackCopy
