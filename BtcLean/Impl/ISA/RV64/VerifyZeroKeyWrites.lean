import BtcLean.Impl.ISA.RV64.VerifyZeroKeyBackup
import BtcLean.Impl.ISA.RV64.VerifyNullWrites

/-!
  # Preserving both original RV64 slots across the saved copy

  The verifier writes the caller spills and the saved vector header
  outside the active array. Only the original signature can supply
  a payload buffer that must survive those writes.

  Checked claims:
  * The saved copy leaves the active array and signature intact.
  * Spilling the cursor preserves both source vectors for the copy loop.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open Verify
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept)
open SequencePool (headers payload)
open Eval.Payload.Initial (zeroKeyItems)

set_option maxRecDepth 65536

variable {m heap : Memory} {xs : List UInt8} {a : Word} {n : Nat}

private theorem signatureGap
    (stack : ItemStack permissions live m sp (headers 2) 2 (zeroKeyItems xs)) :
    DisjointRead sp 720 (signaturePtr (payload 0) xs) xs.length := by
  by_cases empty : xs = []
  · simp [empty, DisjointRead]
  have fresh := stack.owned.fresh (ptr := signaturePtr (payload 0) xs) (bytes := xs)
    List.mem_cons_self (List.length_pos_of_ne_nil empty)
  exact (fresh.apart (kept (by decide))).flip

private theorem signatureAway (bound : xs.length ≤ 520) :
    DisjointRead backup 3072 (signaturePtr (payload 0) xs) xs.length := by
  by_cases empty : xs = []
  · simp [empty, DisjointRead]
  rw [signaturePtr, ite_eq_right empty]
  apply EngineWitness.separate (by decide)
  · change 0x4000000 + xs.length ≤ 2 ^ 64
    omega
  · right
    change 0x4000000 + xs.length ≤ 0x4300000
    omega

private theorem BackupWrites.unchanged (effect : BackupWrites m heap)
    (frame : DisjointRead sp 720 a n) (pool : DisjointRead backup 3072 a n) :
    readLE heap a n = readLE m a n := by
  obtain ⟨_, _, spill, copy, install⟩ := effect
  have short : DisjointRead sp 24 a n := fun i hi => le_trans (by decide : 24 ≤ 720) (frame i hi)
  exact (install _ _ (frame.storeField 80 24 (by decide))).trans
    ((copy _ _ pool).trans (spill _ _ short))

/-- Creating and publishing the saved stack preserves the original
array, its two occupied headers and every signature byte. -/
theorem BackupWrites.zeroKeyActive (effect : BackupWrites m heap)
    (stack : ItemStack permissions live m sp (headers 2) 2 (zeroKeyItems xs))
    (bound : xs.length ≤ 520) :
    ItemStack permissions live heap sp (headers 2) 2 (zeroKeyItems xs) := by
  have frame : Span live sp 720 := kept (by decide)
  have slots : DisjointRead sp 720 (headers 2) 48 := stack.apart frame
  have safe : DisjointRead backup 3072 (headers 2) 48 :=
    EngineWitness.separate (by decide) (by decide) (.inr (by decide))
  refine { stack with
    header := stack.header.after ?_
    entries := stack.entries.after (StackItems.headersOfReads ?_) ?_ }
  · obtain ⟨_, _, spill, copy, install⟩ := effect
    have gap : DisjointRead (sp + 80) 24 (sp + 56) 24 := DisjointRead.atOffsets _ (by decide)
    have lowGap : DisjointRead sp 24 (sp + 56) 24 :=
      EngineWitness.separate (by decide) (by decide) (.inl (by decide))
    intro i hi
    exact (install _ _ (gap.field i 8 hi)).trans
      ((copy _ _ ((backupApart.field 56 24 (by decide)).field i 8 hi)).trans
        (spill _ _ (lowGap.field i 8 hi)))
  · intro i k fit
    exact effect.unchanged (slots.field i k fit) (safe.field i k fit)
  intro ptr bytes member i hi
  rcases List.mem_cons.mp member with eq | later
  · cases eq
    have eq := effect.unchanged ((signatureGap stack).field i 1 (by omega))
      ((signatureAway bound).field i 1 (by omega))
    rw [readByte, readByte] at eq
    simpa [signaturePtr, word, BitVec.zeroExtend, BitVec.truncate] using
      congrArg (BitVec.truncate 8) eq
  have eq := List.mem_singleton.mp later
  cases eq
  simp at hi

/-- The caller's initial spill preserves the two source slots and
the allocation that supplies any nonempty signature bytes. -/
theorem zeroKeySources
    (stack : ItemStack permissions live m sp (headers 2) 2 (zeroKeyItems xs))
    (spill : Framed m heap sp 24) :
    let ptr := signaturePtr (payload 0) xs
    Span permissions.readable (headers 2) 48 ∧
    (0 < xs.length → Span permissions.readable (payload 0) xs.length) ∧
    Output.Holds heap (headers 2) ptr (ptr + word xs.length) xs ∧
    Output.Header heap (headers 2 + 24) 0 0 0 := by
  have slots : DisjointRead sp 720 (headers 2) 48 := stack.apart (kept (by decide))
  have short : ∀ {a n}, DisjointRead sp 720 a n → DisjointRead sp 24 a n :=
    fun gap i hi => le_trans (by decide : 24 ≤ 720) (gap i hi)
  have left : DisjointRead sp 24 (headers 2) 24 :=
    by simpa using (short slots).field 0 24 (by decide)
  have right := (short slots).field 24 24 (by decide)
  refine ⟨stack.slots.1.2.1, ?_,
    ⟨stack.entries.head.1.after fun i hi => spill _ _ (left.field i 8 hi),
      fun i hi => (spill.byte (short (signatureGap stack)) hi).trans (stack.entries.head.2 i hi)⟩,
    stack.entries.tail.head.1.after fun i hi => spill _ _ (right.field i 8 hi)⟩
  intro pos
  have ptr : signaturePtr (payload 0) xs = payload 0 := ite_eq_right (List.ne_nil_of_length_pos pos)
  rw [← ptr]
  exact (stack.owned.fresh List.mem_cons_self pos).1.2.1

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
