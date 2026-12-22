import RattleMemoryPrefix
import BtcLean.Impl.ISA.CoreHeap

/-!
  # Aligned memory and the first RET in Bitcoin Core finality

  The loader supplies the stack, thread-local storage and transaction
  alignments. A 24-byte frame holds the guard copied from FS. Each
  CTxIn occupies 104 bytes, so advancing the cursor preserves alignment
  of the four-byte sequence field.

  Checked claims:
  * Both the FS-relative guard and its stack copy are naturally aligned.
  * The helper reaches only aligned operand addresses before the first RET.
  * The first RET reads the return address from the original stack.
  * The call to the failure handler is unreachable before that RET.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.ISA.Core (Inputs)
open BtcLean.Impl.Btcd.RiscV (DisjointRead readLE_store64 store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

variable {base ra fs : Word}

private def Saved (m : Memory) (sp fs ra : Word) : Prop :=
  (sp + 8).toNat % 8 = 0 ∧ (fs + 40).toNat % 8 = 0 ∧
  readLE m (sp + 8) 8 = readLE m (fs + 40) 8 ∧
  (sp + 24).toNat % 8 = 0 ∧ readLE m (sp + 24) 8 = ra

private theorem finish (r : Nat → Word) (m : Memory) (f : Flags)
    (hm : Mapped base coreAMD64 m) (saved : Saved m (r 4) fs ra) :
    PrefixSafe ⟨base + 89, r, f, m, fs⟩ ra := by
  obtain ⟨guard, tls, same, sp, address⟩ := saved
  align_x86 hm
  simp only [zeroAdd, same]
  refine ⟨guard, tls, ?_⟩
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
  align_x86 hm
  exact ⟨sp, address⟩

private theorem loop (x : BitVec 32) (xs : List (BitVec 32)) (r : Nat → Word)
    (m : Memory) (f : Flags) (hm : Mapped base coreAMD64 m)
    (saved : Saved m (r 4) fs ra) (inputs : Inputs m (r 0) (r 2) (x :: xs))
    (cursor : (r 0).toNat % 4 = 0) :
    PrefixSafe ⟨base + 81, r, f, m, fs⟩ ra := by
  induction xs generalizing x r f with
  | _ =>
    have field : (r 0 + 72).toNat % 4 = 0 := by
      rw [BitVec.toNat_add, show (72 : Word).toNat = 72 from rfl]
      omega
    have tail := inputs.next.2.2
    align_x86 hm
    simp only [zeroAdd]
    refine ⟨field, ?_⟩
    split
    · align_x86 hm
      first
      | rw [beq_iff_eq.mpr tail.empty, ite_eq_left rfl]
        align_x86 hm
        exact finish _ _ _ hm saved
      | rename_i y ys ih _
        rw [beq_eq_false_iff_ne.mpr tail.next.1, ite_eq_right (by decide : false ≠ true)]
        refine ih y _ _ saved tail ?_
        change (r 0 + 104).toNat % 4 = 0
        rw [BitVec.toNat_add, show (104 : Word).toNat = 104 from rfl]
        omega
    · align_x86 hm 89
      exact finish _ _ _ hm saved

private theorem scan (xs : List (BitVec 32)) (r : Nat → Word)
    (m : Memory) (f : Flags) (hm : Mapped base coreAMD64 m)
    (saved : Saved m (r 4) fs ra)
    (inputs : Inputs m (readLE m (r 7) 8) (readLE m (r 7 + 8) 8) xs)
    (tx : (r 7).toNat % 8 = 0)
    (vector : xs ≠ [] → (readLE m (r 7) 8).toNat % 4 = 0) :
    PrefixSafe ⟨base + 54, r, f, m, fs⟩ ra := by
  have edge : (r 7 + 8).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
    omega
  align_x86 hm
  simp only [zeroAdd, addZero]
  refine ⟨tx, edge, ?_⟩
  cases xs with
  | nil =>
    rw [beq_iff_eq.mpr inputs.empty, ite_eq_right (by decide : (!true) ≠ true)]
    align_x86 hm
    exact finish _ _ _ hm saved
  | cons x xs =>
    rw [beq_eq_false_iff_ne.mpr inputs.next.1, ite_eq_left (by decide : (!false) = true)]
    exact loop x xs _ _ _ hm saved inputs (vector (by simp))

private theorem cutoff (xs : List (BitVec 32)) (r : Nat → Word)
    (m : Memory) (f : Flags) (hm : Mapped base coreAMD64 m)
    (saved : Saved m (r 4) fs ra)
    (inputs : Inputs m (readLE m (r 7) 8) (readLE m (r 7 + 8) 8) xs)
    (tx : (r 7).toNat % 8 = 0)
    (vector : xs ≠ [] → (readLE m (r 7) 8).toNat % 4 = 0) :
    PrefixSafe ⟨base + 49, r, f, m, fs⟩ ra := by
  align_x86 hm
  split
  · exact finish _ _ _ hm saved
  · exact scan xs _ _ _ hm saved inputs tx vector

private theorem check (xs : List (BitVec 32)) (r : Nat → Word)
    (m : Memory) (f : Flags) (hm : Mapped base coreAMD64 m)
    (saved : Saved m (r 4) fs ra)
    (inputs : Inputs m (readLE m (r 7) 8) (readLE m (r 7 + 8) 8) xs)
    (tx : (r 7).toNat % 8 = 0)
    (vector : xs ≠ [] → (readLE m (r 7) 8).toNat % 4 = 0) :
    PrefixSafe ⟨base + 27, r, f, m, fs⟩ ra := by
  have lock : (r 7 + 52).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, show (52 : Word).toNat = 52 from rfl]
    omega
  align_x86 hm
  simp only [zeroAdd]
  refine ⟨lock, ?_⟩
  split
  · exact finish _ _ _ hm saved
  · align_x86 hm 49
    split_ifs <;> exact cutoff xs _ _ _ hm saved inputs tx vector

variable {r : Nat → Word} {m : Memory} {f : Flags}
  {lock : BitVec 32} {xs : List (BitVec 32)}
  (mapped : Mapped base coreAMD64 m)
  (apart : DisjointRead (r 4 - 24) 24 base coreAMD64.size)
  (guard : DisjointRead (r 4 - 24) 24 (fs + 40) 8)
  (heap : Core.Heap m (r 4 - 24) 24 (r 7) lock xs)
  (stack : (r 4).toNat % 8 = 0) (tls : fs.toNat % 8 = 0)
  (tx : (r 7).toNat % 8 = 0)
  (vector : xs ≠ [] → (readLE m (r 7) 8).toNat % 4 = 0)

include mapped apart guard heap stack tls tx vector

private theorem at_entry :
    PrefixSafe ⟨base, r, f, m, fs⟩ (readLE m (r 4) 8) := by
  let out := store64 m (r 4 - 24 + 8) (readLE m (fs + 40) 8)
  have hm : Mapped base coreAMD64 out :=
    mapped.afterStore 8 _ (apart.storeField 8 8 (by decide))
  have same : ∀ a n, DisjointRead (r 4 - 24) 24 a n → readLE out a n = readLE m a n :=
    fun _ _ safe => (safe.storeField 8 8 (by decide)).read_store m _
  have saved : DisjointRead (r 4 - 24) 24 (r 4) 8 := by
    have h : DisjointRead (r 4 + (-24)) 24 (r 4 + 0) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rwa [BitVec.add_neg_eq_sub, addZero] at h
  have slot : (r 4 - 24 + 8).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (24 : Word).toNat = 24 from rfl,
      show (8 : Word).toNat = 8 from rfl]
    omega
  have source : (fs + 40).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (40 : Word).toNat = 40 from rfl]
    omega
  have frame : Saved out (r 4 - 24) fs (readLE m (r 4) 8) := by
    unfold Saved
    rw [BitVec.sub_add_cancel, same _ _ guard]
    exact ⟨slot, source, readLE_store64 .., stack, same _ _ saved⟩
  have first : DisjointRead (r 4 - 24) 24 (r 7) 8 := fun i hi => heap.header i (by omega)
  rw [← BitVec.add_zero base]
  align_x86 mapped
  simp only [zeroAdd]
  refine ⟨source, slot, check xs _ out _ hm frame (heap.after same).2 tx ?_⟩
  change xs ≠ [] → (readLE out (r 7) 8).toNat % 4 = 0
  rwa [same _ _ first]

/-- The original Core heap and frame hypotheses, with ABI alignment on
the stack, TLS, transaction and nonempty vector, suffice for every data
access through the first RET. That RET reads the original caller PC. -/
theorem core_aligned :
    AlignedUntilRet ⟨base, r, f, m, fs⟩ ∧
    FirstReturn ⟨base, r, f, m, fs⟩ (readLE m (r 4) 8) :=
  (at_entry mapped apart guard heap stack tls tx vector).out

/-- The frame and guard do not alias, so the saved guard always
matches at the epilogue. No prefix through the first RET reaches
the CALL to the stack-check failure handler. -/
theorem core_noCall : NoCallUntilRet ⟨base, r, f, m, fs⟩ :=
  (at_entry mapped apart guard heap stack tls tx vector).noCall

#assert_axioms core_aligned
#assert_axioms core_noCall

end BtcLean.Impl.ISA.X86.Rattle
