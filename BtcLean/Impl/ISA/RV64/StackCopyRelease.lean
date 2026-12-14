import BtcLean.Impl.ISA.RV64.StackCopyRelocate

/-!
  # Releasing the old RV64 stack storage

  The linked helper has moved the earlier headers but has not yet
  published the new allocation. A nonnull source requires a sized
  release of the old array.

  Checked claims:
  * The old allocation and its size are passed to operator delete.
  * After the call the helper installs all three pointers and reaches
    the guard check without modifying any other bytes.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard beginPtr endPtr capacity dest slot : Word} {count : Nat}

private theorem overflowWord {a : Word} (image : Text.Mapped a coreRV64VectorOverflow m) :
    readLE m a 8 = 0x0aaaaaaaaaaaaaab := by
  simp only [readLE]
  rw [image 0 (by decide), image 1 (by decide), image 2 (by decide), image 3 (by decide),
    image 4 (by decide), image 5 (by decide), image 6 (by decide), image 7 (by decide)]
  rfl

private theorem movedCount (a : Word) (pos : 0 < count) (bound : count ≤ 1000) :
    (((a + word (24 * count) + -24 - a) >>> 3 * 0x0aaaaaaaaaaaaaab) <<< 3) >>> 3 + 1 =
      word count := by
  cases count with
  | zero => omega
  | succ k =>
    have diff : a + word (24 * (k + 1)) + -24 - a = word (24 * k) := by
      rw [← Relocated.advanceSlot, BitVec.add_assoc _ 24, show (24 : Word) + -24 = 0#64 by decide,
        BitVec.add_zero, BitVec.add_comm, BitVec.add_sub_cancel]
    have triple : word (24 * k) >>> 3 = word (k * 3) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, word, word, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have recover : (word (k * 3) * 0x0aaaaaaaaaaaaaab) <<< 3 = word (k * 8) := by
      rw [BitVec.shiftLeft_eq_mul_twoPow, word, word, BitVec.ofNat_mul, BitVec.ofNat_mul,
        BitVec.mul_assoc, BitVec.mul_assoc]
      rfl
    have div : word (k * 8) >>> 3 = word k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, word, word, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [diff, triple, recover, div, word, word, BitVec.ofNat_add]
    rfl

private theorem headerBytes (k : Nat) :
    (word k <<< 1 + word k) <<< 3 = word (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- After the last header has been copied, the linked helper requests
a sized release of the old storage. -/
theorem releaseOld (mapped : Text.Mapped base coreRV64StackCopy m)
    (extra : DataAccess p.readable (base + 0x2f6bd2#64) 8)
    (image : Text.Mapped (base + 0x2f6bd2#64) coreRV64VectorOverflow m)
    (nonzero : beginPtr ≠ 0) (pos : 0 < count) (bound : count ≤ 1000)
    (stack : DataAccess p.readable (r 10 + 16) 8)
    (limit : readLE m (r 10 + 16) 8 = beginPtr + word (24 * count))
    (held : Moving sp guard beginPtr (beginPtr + word (24 * count)) capacity dest
      (beginPtr + word (24 * count)) slot r regs)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 230, regs, m⟩ (fun t =>
      t.pc = base + 0x259900 ∧ t.regs 1 = base + 356 ∧ t.regs 10 = beginPtr ∧
      t.regs 11 = word (24 * count) ∧ Kept sp guard r t.regs ∧ t.regs 9 = capacity ∧
      t.regs 19 = r 10 ∧ t.regs 20 = dest ∧
      t.regs 23 = dest + word (24 * (count + 1)) ∧ t.mem = m) := by
  obtain ⟨keep, last, cap, firstPtr, dst, saved, point, old, next⟩ := held
  rv_block mapped
  refine ⟨extra, ?_⟩
  rw [last, point, ite_eq_left (by simp)]
  rv_block mapped
  rw [firstPtr, ite_eq_right (by simpa using nonzero)]
  rv_block mapped
  simp only [BitVec.reduceAdd, BitVec.reduceNeg]
  rw [Guard.aligned_add ex.1 (by decide), dst, firstPtr, limit]
  refine ⟨stack, _, .refl, rfl, rfl, rfl, ?_, keep, cap, dst, saved, ?_, rfl⟩
  · change beginPtr + word (24 * count) - beginPtr = word (24 * count)
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · simp (config := { decide := true }) only [put_apply, ↓reduceIte]
    rw [overflowWord image]
    have h := movedCount beginPtr pos bound
    rw [BitVec.add_assoc] at h
    simp only [BitVec.reduceNeg] at h
    rw [h, headerBytes, saved, ← Relocated.advanceSlot, BitVec.add_comm _ (dest + 24)]
    simp only [BitVec.add_assoc, BitVec.add_comm (24 : Word)]

/-- After the release the helper installs all three cursors of the
new vector and reaches the guard check. -/
theorem installMoved (mapped : Text.Mapped base coreRV64StackCopy m)
    (write : Span p.writable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (keep : Kept sp guard r regs) (cap : regs 9 = word (2 * count))
    (dst : regs 19 = r 10) (saved : regs 20 = dest)
    (finish : regs 23 = dest + word (24 * (count + 1)))
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 356, regs, m⟩ (fun t =>
      t.pc = base + 378 ∧ Kept sp guard r t.regs ∧
      Output.Header t.mem (r 10) dest (dest + word (24 * (count + 1)))
        (dest + word (24 * (2 * count))) ∧ Scan.Framed m t.mem (r 10) 24) := by
  rv_block mapped
  rw [cap, dst, saved]
  rw [headerBytes, BitVec.add_comm _ dest]
  have a16 : DataAccess p.writable (r 10 + 16) 8 :=
    Spend.rvSlot write sa (by decide) (by decide) (by decide)
  refine ⟨a16, ?_⟩
  have top : Text.Mapped base coreRV64StackCopy
      (store64 m (r 10 + 16) (dest + word (24 * (2 * count)))) := by
    intro i hi
    exact (a16.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (mapped i hi)
  rv_block top
  rw [dst, saved]
  have a0 : DataAccess p.writable (r 10) 8 := ⟨sa, by simpa using write.field 0 8 (by decide)⟩
  refine ⟨a0, ?_⟩
  have start : Text.Mapped base coreRV64StackCopy
      (store64 (store64 m (r 10 + 16) (dest + word (24 * (2 * count)))) (r 10) dest) := by
    intro i hi
    exact (a0.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (top i hi)
  rv_block start
  rw [dst, finish]
  refine ⟨Spend.rvSlot write sa (by decide) (by decide) (by decide), _, .refl, rfl, keep, ?_, ?_⟩
  · have zero (m : Memory) : store64 m (r 10) dest = store64 m (r 10 + 0) dest := by simp
    rw [zero]
    unfold Output.Header
    conv => lhs; arg 1; arg 2; rw [← show r 10 + 0 = r 10 from BitVec.add_zero _]
    simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]
  · apply Scan.Framed.write (by decide)
    conv => arg 2; arg 2; rw [← show r 10 + 0 = r 10 from BitVec.add_zero _]
    apply Scan.Framed.write (by decide)
    apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.StackCopy
