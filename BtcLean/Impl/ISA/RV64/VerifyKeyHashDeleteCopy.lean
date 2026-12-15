import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteTransfer

/-!
  # The empty and nonempty copy paths rejoin

  The first iteration visits the size update but skips the byte loop.
  Later iterations consume the difference between the two input cursors.

  Checked claims:
  * Both paths reach the same comparison with exactly the requested bytes copied.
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

/-- Reloading the temporary count after the byte loop gives the new
size and does not change either input or the copy cursors. -/
theorem deleteReload
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt idx) len removed)
    (count : readLE m (deleteFrame + 100) 4 = word len) (bound : len ≤ 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 196, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 198 ∧ DeleteRegs r t.regs (lockAt idx) len removed ∧
      t.mem = m) := by
  obtain ⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, _, stop, op⟩ := regs
  rv_block mapped 198
  rw [top, count, Tokenizer.extend_small (by omega : len < 2 ^ 31)]
  exact ⟨access (by decide), _, .refl, rfl,
    ⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, rfl, stop, op⟩, rfl⟩

/-- The concrete post-move path updates the size and copies the
pending bytes. When both cursors agree it goes straight to the test. -/
theorem deleteCopy
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : CopyRegs r q idx len n removed)
    (count : readLE m (deleteFrame + 100) 4 = word len) (src : idx + n ≤ 25)
    (dst : len + n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 164, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 198 ∧
      DeleteRegs r t.regs (lockAt (idx + n)) (len + n) removed ∧
      Core.Copy.Prefix (deleteCount m (len + n)) t.mem (lockAt idx) (resultAt len) n n) := by
  obtain ⟨v, start, site, next, cur, wide, mem⟩ := updateDelete mapped ex regs count dst
  by_cases zero : n = 0
  · subst n
    rw [ite_eq_left rfl] at site
    exact ⟨v, start, site, next, by rw [mem]; exact Core.Copy.start⟩
  rw [ite_eq_right zero] at site
  obtain ⟨w, setup, pc, ready, cursor, stop, same⟩ :=
    deleteLimit (start.mapped mapped ex.2) ex next cur wide
  rw [← site] at setup
  obtain ⟨x, run, tail, copied, body⟩ :=
    deleteTransfer (setup.mapped (start.mapped mapped ex.2) ex.2) ex
      ready cursor stop (Nat.pos_of_ne_zero zero) src dst
  rw [← pc] at run
  have after := run.mapped (setup.mapped (start.mapped mapped ex.2) ex.2) ex.2
  rw [same, mem] at body
  have countAt : readLE x.mem (deleteFrame + 100) 4 = word (len + n) := by
    rw [body.1 _ _ (deleteBounds src dst).2.2.2, deleteCount_value _ dst]
  obtain ⟨t, finish, last, state, heap⟩ := deleteReload after ex copied countAt dst
  rw [← tail] at finish
  exact ⟨t, start.trans (setup.trans (run.trans finish)), last, state, heap.symm ▸ body⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
