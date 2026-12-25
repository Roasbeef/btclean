import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.X86.ScriptHashRedeemCode

/-!
  # The byte loop for the redeem script on x86-64

  VerifyScript copies the redeem script byte by byte. The loop is the same
  for a short script in the object and for a longer one in its own block.

  Checked claims:
  * The loop copies every byte and changes nothing else.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {m heap : Memory} {fs sp a new keep v : Word} {l i : Nat}
  {r : Nat → Word} {f : Flags}

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- From a nonempty script the loop reaches its end with a complete copy. -/
private theorem fillLoop (linked : Linked p m) (r3 : r 3 = a) (r2 : r 2 = new) (r0 : r 0 = 0#64)
    (r7 : r 7 = word l) (small : l ≤ 520) (pos : l ≠ 0) (read : UserSpan p.readable a l)
    (write : UserSpan p.writable new l) (apart : DisjointRead new l a l) :
    CheckedArrives p ⟨verifyEntry + 2469, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2485 ∧ t.fsBase = fs ∧ ByteCopy m t.mem new a l l ∧
      ∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j) := by
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨verifyEntry + 2469, r, f, m, fs⟩ t ∧
      t.pc = (if i = l then verifyEntry + 2485 else verifyEntry + 2469) ∧ t.fsBase = fs ∧
      ByteCopy m t.mem new a l i ∧ t.regs 0 = word i ∧ ∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j by
    obtain ⟨t, path, pc, tls, copied, -, kept⟩ := this l le_rfl
    exact ⟨by dsimp only; decide, t, path, pc.trans (ite_eq_left rfl), tls, copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, rfl, .start, r0, fun _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, index, kept⟩ := ih (by omega)
    obtain rfl : c = verifyEntry + 2469 := pc.trans (ite_eq_right (by omega))
    obtain rfl : fs' = fs := tls
    have own : ∀ q ∈ [(new, l)], UserSpan p.writable q.1 q.2 :=
      List.forall_mem_singleton.mpr write
    obtain ⟨-, t, step, pc', tls', index', kept', mem⟩ := fillByte (fs := fs') (f := f')
      (linked.changes copied.changes own) ((kept 3 (by decide) (by decide)).trans r3)
      ((kept 2 (by decide) (by decide)).trans r2) index
      ((kept 7 (by decide) (by decide)).trans r7) small (by omega) (read.field i 1 (by omega))
      (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', tls', ?_, index', fun j zero one =>
      (kept' j zero one).trans (kept j zero one)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart _ (byte_low _)

/-- The size is stored and all bytes are copied. -/
theorem fillScript (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r3 : r 3 = a) (r13 : r 13 = a + word l) (small : l ≤ 520)
    (r2 : r 2 = new) (r0 : r 0 = v) (cell : readLE m (sp + 56#64) 8 = keep)
    (read : UserSpan p.readable a l) (write : UserSpan p.writable new l)
    (apart : DisjointRead new l a l) (away : Apart (new, l) (sp + 56#64, 8)) :
    CheckedArrives p ⟨verifyEntry + 2443, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2492 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧
      t.regs 14 = r 14 ∧ t.regs 6 = r 6 ∧
      ByteCopy (storeLE 4 m (sp + 268#64) v) t.mem new a l l) := by
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, t14, t6, t3, t2, t7, t0, t10, same⟩ :=
    fillStart (f := f) (fs := fs) linked room frame r3 r13 small cell r0
  have linkedT := linked.trace path
  obtain ⟨pcU, g, f', heap, fs'⟩ := t
  dsimp only at *
  subst tlsT same
  by_cases none : l = 0
  · subst none
    exact ⟨by dsimp only; decide, _, path, pcT.trans (ite_eq_left rfl), rfl, ⟨t4, t5, t15⟩, t12,
      t14, t6, .start⟩
  · obtain rfl := pcT.trans (ite_eq_right none)
    obtain ⟨-, u, path2, pcU, tlsU, copied, kept⟩ := fillLoop (f := f') (fs := fs') linkedT t3
      (t2.trans r2) t0 t7 small none read write apart
    have linkedU := linkedT.trace path2
    have cellU : readLE u.mem (sp + 56#64) 8 = keep := by
      rw [copied.changes.read (Clear.apart (r := (sp + 56#64, 8))
        (List.forall_mem_singleton.mpr away))]
      stack_reads
      exact cell
    obtain ⟨pcW, g', f2, heap2, fs2⟩ := u
    dsimp only at *
    subst pcU tlsU
    obtain ⟨-, w, path3, pcW, tlsW, regs, same⟩ := fillDone (f := f2) (fs := fs2) linkedU room
      ((kept 5 (by decide) (by decide)).trans (t5.trans frame))
      ((kept 10 (by decide) (by decide)).trans t10) cellU
    have all (j : Nat) (zero : j ≠ 0) (one : j ≠ 1) : w.regs j = g j :=
      (regs j).trans (kept j zero one)
    refine ⟨by dsimp only; decide, w, path.trans (path2.trans path3), pcW, tlsW,
      ⟨(all 4 (by decide) (by decide)).trans t4, (all 5 (by decide) (by decide)).trans t5,
        (all 15 (by decide) (by decide)).trans t15⟩, (all 12 (by decide) (by decide)).trans t12,
      (all 14 (by decide) (by decide)).trans t14, (all 6 (by decide) (by decide)).trans t6, ?_⟩
    rw [same]
    exact copied

end BtcLean.Impl.ISA.X86.ScriptHash
