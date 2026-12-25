import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.RV64.CoreScriptHashRedeemCode

/-!
  # The byte loop for the redeem script on RV64

  VerifyScript copies the redeem script byte by byte. The loop is the same
  for a short script in the object and for a longer one in its own block.

  Checked claims:
  * The loop copies every byte and changes nothing else.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {x y z top a dst : Word} {l i : Nat}

/-- Show that a step keeps the registers around the redeem script. -/
local macro "fill_kept" : tactic => `(tactic| simp [VerifyCall.tried, VerifyCall.held,
  VerifyCall.live, put_apply])

/-- The size word is stored. -/
private theorem fillStart (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.filling x y z top a dst l) r) (small : l ≤ 520) :
    CheckedArrives p ⟨verifyEntry + 1334, r, m⟩ fun t =>
      t.mem = storeLE 4 m (R.sp + 180#64) (heldSize l) ∧ Regs (R.tried x y z) t.regs ∧
      if l = 0 then t.pc = verifyEntry + 1366 ∧ t.regs 13 = top
      else t.pc = verifyEntry + 1342 ∧ t.regs 14 = a ∧ t.regs 15 = dst ∧
        t.regs 12 = dst + word l := by
  have old := headRegs hold
  have r2 := (triedRegs old).1
  obtain ⟨r11, r12, r13, r14, r15, r16⟩ : r 11 = heldSize l ∧ r 12 = word l ∧ r 13 = top ∧
      r 14 = a ∧ r 15 = dst ∧ r 16 = a + word l := by
    have more : Regs [(11, heldSize l), (12, word l), (13, top), (14, a), (15, dst),
      (16, a + word l)] r := fun v mem => hold v (List.mem_append_right _ mem)
    simpa [Regs] using more
  refine enterPiece .redeem 286 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : l = 0
  · have test : (a + word l == a) = true := by simp [none, word]
    rv_steps 1 code ex room [r2, r11]
    rv_steps 1 code ex room [r16, r14, test, ↓reduceIte]
    exact ⟨_, .refl, rfl, keepRegs old (by fill_kept),
      Eq.mpr (ite_eq_left none) ⟨by dsimp only; decide, r13⟩⟩
  · have test : (a + word l == a) = false := X86.Counts.differ a (by omega) (by omega)
    rv_steps 1 code ex room [r2, r11]
    rv_steps 1 code ex room [r16, r14, test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r12, r15] 294
    exact ⟨_, .refl, rfl, keepRegs old (by fill_kept),
      Eq.mpr (ite_eq_right none) ⟨by dsimp only; decide, r14, r15, BitVec.add_comm _ _⟩⟩

/-- One byte is copied. -/
private theorem fillByte (linked : Linked p m) (hold : Regs (R.tried x y z) r)
    (r14 : r 14 = a + word i) (r15 : r 15 = dst + word i) (r12 : r 12 = dst + word l)
    (small : l ≤ 520) (lt : i < l) (read : Span p.readable (a + word i) 1)
    (write : Span p.writable (dst + word i) 1) :
    CheckedArrives p ⟨verifyEntry + 1342, r, m⟩ fun t =>
      t.pc = verifyEntry + (if i + 1 = l then 1358 else 1342) ∧ Regs (R.tried x y z) t.regs ∧
      t.regs 14 = a + word (i + 1) ∧ t.regs 15 = dst + word (i + 1) ∧
      t.regs 12 = dst + word l ∧ t.mem = storeLE 1 m (dst + word i) (readLE m (a + word i) 1) := by
  have next (b : Word) : b + (word i + 1#64) = b + word (i + 1) :=
    congrArg (b + ·) (X86.Counts.add i 1)
  have load : DataAccess p.readable (a + word i) 1 := ⟨Nat.mod_one _, read⟩
  have store : DataAccess p.writable (dst + word i) 1 := ⟨Nat.mod_one _, write⟩
  have test : (dst + word (i + 1) == dst + word l) = decide (i + 1 = l) := by
    rw [← X86.Counts.same (n := i + 1) (k := l) (by omega) (by omega), Bool.eq_iff_iff]
    simp
  refine enterPiece .redeem 294 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r14, r15, next, BitVec.add_zero]
  rv_steps 1 code ex linked [r12, next, test, bne]
  refine ⟨_, .refl, ?_, keepRegs hold (by fill_kept), rfl, rfl, r12, ?_⟩
  · by_cases last : i + 1 = l
    · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      decide
    · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
      decide
  · rfl

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (heap : Memory) (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- From a nonempty script the loop reaches its end with a complete copy. -/
private theorem fillLoop (linked : Linked p m) (hold : Regs (R.tried x y z) r) (r14 : r 14 = a)
    (r15 : r 15 = dst) (r12 : r 12 = dst + word l) (small : l ≤ 520) (pos : l ≠ 0)
    (read : Span p.readable a l) (write : Span p.writable dst l)
    (apart : DisjointRead dst l a l) :
    CheckedArrives p ⟨verifyEntry + 1342, r, m⟩ fun t =>
      t.pc = verifyEntry + 1358 ∧ Regs (R.tried x y z) t.regs ∧ ByteCopy m t.mem dst a l l := by
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨verifyEntry + 1342, r, m⟩ t ∧
      t.pc = verifyEntry + (if i = l then 1358 else 1342) ∧ Regs (R.tried x y z) t.regs ∧
      ByteCopy m t.mem dst a l i ∧ t.regs 14 = a + word i ∧ t.regs 15 = dst + word i ∧
      t.regs 12 = dst + word l by
    obtain ⟨t, path, pc, regs, copied, -⟩ := this l le_rfl
    rw [ite_eq_left rfl] at pc
    exact ⟨t, path, pc, regs, copied⟩
  intro i bound
  induction i with
  | zero =>
    refine ⟨_, .refl, ?_, hold, .start, by simpa [word] using r14, by simpa [word] using r15, r12⟩
    rw [ite_eq_right (by omega)]
  | succ i ih =>
    obtain ⟨⟨c, g, heap⟩, path, pc, regs, copied, g14, g15, g12⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at pc
    dsimp only at *
    subst pc
    have own : ∀ q ∈ [(dst, l)], Span p.writable q.1 q.2 := List.forall_mem_singleton.mpr write
    obtain ⟨t, step, pc', regs', t14, t15, t12, mem⟩ := fillByte
      (linked.changes copied.changes own) regs g14 g15 g12 small (by omega)
      (read.field i 1 (by omega)) (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', regs', ?_, t14, t15, t12⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart _ (byte_low ..)

/-- The bounds of the stack are loaded again. -/
private theorem fillDone (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (first : readLE m (R.sp + 56#64) 8 = a)
    (last : readLE m (R.sp + 64#64) 8 = top) (some : top ≠ a) :
    CheckedArrives p ⟨verifyEntry + 1358, r, m⟩ fun t =>
      t.pc = verifyEntry + 1366 ∧ Regs (R.tried x y z) t.regs ∧ t.regs 13 = top ∧ t.mem = m := by
  have r2 := (triedRegs hold).1
  have test : (a == top) = false := beq_eq_false_iff_ne.mpr some.symm
  refine enterPiece .redeem 310 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, first, last, test, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by fill_kept), rfl, rfl⟩

/-- The size is stored and all bytes are copied. The header of the stack is
at `out`. -/
theorem fillScript {out : Word} (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.filling x y z top a dst l) r) (small : l ≤ 520)
    (first : readLE m (R.sp + 56#64) 8 = out) (last : readLE m (R.sp + 64#64) 8 = top)
    (some : top ≠ out) (read : Span p.readable a l) (write : Span p.writable dst l)
    (apart : DisjointRead dst l a l) (away : Apart (dst, l) (R.sp + 56#64, 16)) :
    CheckedArrives p ⟨verifyEntry + 1334, r, m⟩ fun t =>
      t.pc = verifyEntry + 1366 ∧ Regs (R.tried x y z) t.regs ∧ t.regs 13 = top ∧
      ByteCopy (storeLE 4 m (R.sp + 180#64) (heldSize l)) t.mem dst a l l := by
  obtain ⟨t, path, same, regs, rest⟩ := fillStart linked room hold small
  have linkedT := linked.trace path
  obtain ⟨pcU, g, heap⟩ := t
  dsimp only at *
  subst same
  by_cases none : l = 0
  · rw [ite_eq_left none] at rest
    subst none
    exact ⟨_, path, rest.1, regs, rest.2, .start⟩
  · rw [ite_eq_right none] at rest
    obtain ⟨rfl, g14, g15, g12⟩ := rest
    obtain ⟨u, path2, pcU, regsU, copied⟩ := fillLoop linkedT regs g14 g15 g12 small none read
      write apart
    have linkedU := linkedT.trace path2
    have cell (o : Word) (fit : (o - 56#64).toNat + 8 ≤ 16)
        (gap : SlotsApart (180#64, 4) (o, 8)) :
        readLE u.mem (R.sp + o) 8 = readLE m (R.sp + o) 8 := by
      rw [copied.changes.read (Clear.apart (r := (R.sp + o, 8)) (List.forall_mem_singleton.mpr
        (away.mono_right (Part.offsets fit))))]
      exact (storeLE_changes (a := R.sp + 180#64) (n := 4)).read (Clear.apart (r := (R.sp + o, 8))
        (List.forall_mem_singleton.mpr gap.spots))
    have one := (cell 56#64 (by decide) (by decide)).trans first
    have two := (cell 64#64 (by decide) (by decide)).trans last
    obtain ⟨pcW, g', heap2⟩ := u
    dsimp only at *
    subst pcU
    obtain ⟨w, path3, pcW, regsW, w13, same⟩ := fillDone linkedU room regsU one two some
    exact ⟨w, path.trans (path2.trans path3), pcW, regsW, w13, same ▸ copied⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
