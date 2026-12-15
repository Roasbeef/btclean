import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCount

/-!
  # The retained range in the RV64 deletion loop

  The same generic forward-copy rule used for signature construction
  handles each nonempty range in the local result object.

  Checked claims:
  * The concrete loop transfers all bytes once and stops at the next cursor.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open VerifySequenceFixture (readable writable)
open scoped ForwardCopy

/-- A retained range lies inside the original locking program and
ends before the result size word in its separate destination. -/
theorem deleteBounds (src : idx + n ≤ 25) (dst : len + n ≤ 25) :
    Span permissions.readable (lockAt idx) n ∧ Span permissions.writable (resultAt len) n ∧
    DisjointRead (resultAt len) n (lockAt idx) n ∧
    DisjointRead (resultAt len) n (deleteFrame + 100) 4 := by
  have left := lockAt_toNat (by omega : idx ≤ 25)
  have right := resultAt_toNat (by omega : len ≤ 25)
  have endAt : (deleteFrame + 100).toNat = 29940 := rfl
  exact ⟨readable (by omega), writable (by omega) (by omega), away (by omega), away (by omega)⟩

/-- The instruction before the byte loop sets the exclusive limit
to the old result cursor plus the pending byte count. -/
theorem deleteLimit
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt idx) (len + n) removed)
    (cur : q 9 = resultAt len) (wide : q 18 = word n) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 176, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 180 ∧ DeleteRegs r t.regs (lockAt idx) (len + n) removed ∧
      t.regs 9 = resultAt len ∧ t.regs 14 = resultAt len + word n ∧ t.mem = m) := by
  rv_block mapped 180
  rw [cur, wide]
  refine ⟨_, .refl, rfl, regs.keep ?_, cur, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- The linked byte copy advances the source pointer to the iterator
and preserves the registers needed for the subsequent pattern test. -/
theorem deleteTransfer
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt idx) (len + n) removed)
    (cur : q 9 = resultAt len) (limit : q 14 = resultAt len + word n)
    (pos : 0 < n) (src : idx + n ≤ 25) (dst : len + n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 180, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 196 ∧
      DeleteRegs r t.regs (lockAt (idx + n)) (len + n) removed ∧
      Core.Copy.Prefix m t.mem (lockAt idx) (resultAt len) n n) := by
  obtain ⟨read, write, gap, _⟩ := deleteBounds src dst
  obtain ⟨t, run, pc, copied, next, _, keep⟩ := ForwardCopy.run
    (fromReg := 8) (toReg := 9) (tmp := 15) (limit := 14)
    (pc := coreRV64FindAndDeleteBase + 180) (done := coreRV64FindAndDeleteBase + 196)
    (r := q) mapped ex read write gap pos (by omega) regs.2.1 cur limit (by decide)
    (by rv_copy_step ex)
  obtain ⟨live, _, found, cap, count, stop, op⟩ := regs
  rw [← lockAt_add] at next
  refine ⟨t, run, pc, ⟨live.keep ?_, next, (keep 19 (by decide)).trans found,
    (keep 20 (by decide)).trans cap, (keep 22 (by decide)).trans count,
    (keep 23 (by decide)).trans stop, (keep 26 (by decide)).trans op⟩, copied⟩
  intro j hj
  apply keep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
