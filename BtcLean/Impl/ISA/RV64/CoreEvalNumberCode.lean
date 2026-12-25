import BtcLean.Impl.ISA.RV64.CoreEvalHelperPush
import BtcLean.Impl.ISA.RV64.CoreEvalNumeric
import BtcLean.Impl.ISA.Slices

/-!
  # Writing a script number as bytes on RV64

  CScriptNum::serialize appends the bytes of the magnitude one by one to an
  empty vector. X9 holds the rest of the magnitude, X22 the block, X8 the
  end of the bytes and X19 the end of the block. The copies of these
  pointers in the frame are never read.

  Checked claims:
  * The number zero gives an empty vector without a block.
  * The epilogue restores the registers and returns.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp dst d back cell guard x : Word} {r g : Nat → Word}
  {len cap : Nat} {v : Int}

/-- The slots that the function changes. -/
def writerSlots : List (Word × Nat) :=
  [(18446744073709551472#64, 24), (18446744073709551496#64, 120)]

/-- The words that the epilogue reads. -/
def writerSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551496#64, guard), (18446744073709551512#64, g 27),
    (18446744073709551520#64, g 26), (18446744073709551528#64, g 25),
    (18446744073709551536#64, g 24), (18446744073709551544#64, g 23),
    (18446744073709551552#64, g 22), (18446744073709551560#64, g 21),
    (18446744073709551568#64, g 20), (18446744073709551576#64, g 19),
    (18446744073709551584#64, g 18), (18446744073709551592#64, g 9),
    (18446744073709551600#64, g 8), (18446744073709551608#64, back)]

/-- The registers between two bytes. The block at `d` holds `len` of at most
`cap` bytes. X20 holds the number. -/
def digitsLive (g : Nat → Word) (sp dst cell x d : Word) (len cap : Nat) :
    List (Nat × Word) :=
  [(2, sp + 18446744073709551472#64), (3, g 3), (4, g 4), (8, d + word len), (18, dst),
    (19, d + word cap), (20, x), (22, d), (23, cell)]

/-- These registers one by one. -/
theorem digits_all (h : Regs (digitsLive g sp dst cell x d len cap) r) :
    r 2 = sp + 18446744073709551472#64 ∧ r 3 = g 3 ∧ r 4 = g 4 ∧ r 8 = d + word len ∧
    r 18 = dst ∧ r 19 = d + word cap ∧ r 20 = x ∧ r 22 = d ∧ r 23 = cell := by
  simpa [Regs, digitsLive] using h

/-- The table entry of the stack guard, relative to the function. -/
private theorem writerGuard : coreRV64ScriptNumBase + 7060564#64 = guardSlot := by decide

/-- The magnitude of a number. -/
private theorem magnitude (small : v.natAbs < 2 ^ 32) :
    ((BitVec.ofInt 64 v).sshiftRight 63 ^^^ BitVec.ofInt 64 v) +
      -(BitVec.ofInt 64 v).sshiftRight 63 = word v.natAbs := by
  have all (x : BitVec 64) : (x.sshiftRight 63 ^^^ x) + -x.sshiftRight 63 =
      if x.msb then -x else x := by bv_decide
  have nat : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [all, BitVec.msb_eq_toInt, nat]
  by_cases neg : v < 0
  · rw [decide_eq_true neg, ite_eq_left rfl, ← BitVec.ofInt_neg, word, ← BitVec.ofInt_natCast,
      Int.ofNat_natAbs_of_nonpos (by omega)]
  · rw [decide_eq_false neg, ite_eq_right (by decide), word, ← BitVec.ofInt_natCast,
      Int.natAbs_of_nonneg (by omega)]

/-- The words that the epilogue reads are in the frame. -/
local macro "writer_saved " "[" link:Lean.Parser.Tactic.simpLemma "]" : tactic =>
    `(tactic| (
  simp only [Slots, writerSaved, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;>
    rv_norm [$link]))

/-- A nonzero number: the prologue computes the magnitude. -/
theorem writerStart (linked : WriterLinked p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard) (top : r 2 = sp)
    (link : r 1 = back) (at_ : r 10 = dst) (value : r 11 = BitVec.ofInt 64 v)
    (small : v.natAbs < 2 ^ 32) (some : v ≠ 0) :
    CheckedArrives p ⟨coreRV64ScriptNumBase, r, m⟩ (fun t =>
      t.pc = coreRV64ScriptNumBase + 150 ∧
      Regs (digitsLive r sp dst cell (BitVec.ofInt 64 v) 0 0 0) t.regs ∧
      t.regs 9 = word v.natAbs ∧ t.regs 24 = 9223372036854775807#64 ∧
      Changes (spots sp writerSlots) m t.mem ∧ Slots t.mem sp (writerSaved r guard back)) := by
  obtain ⟨linked, ex⟩ := linked
  rw [show coreRV64ScriptNumBase = coreRV64ScriptNumBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have test : (BitVec.ofInt 64 v != 0#64) = true := by
    refine bne_iff_ne.mpr fun same => some ?_
    have nat : (BitVec.ofInt 64 v).toInt = v := by
      rw [BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [← nat, same]
    decide
  have size := magnitude small
  rv_steps 19 linked ex room' [top, writerGuard, at_, value, link, seen.slot, seen.value,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, test] 150
  refine ⟨_, .refl, rfl, ?_, size, by simp [put_apply], by rv_spots, by writer_saved [link]⟩
  simp [Regs, digitsLive, put_apply]

/-- Zero: the result has no block. -/
theorem writerZero (linked : WriterLinked p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard) (top : r 2 = sp)
    (link : r 1 = back) (at_ : r 10 = dst) (value : r 11 = 0) :
    CheckedArrives p ⟨coreRV64ScriptNumBase, r, m⟩ (fun t =>
      t.pc = coreRV64ScriptNumBase + 48 ∧ t.regs 10 = dst ∧
      t.regs 2 = sp + 18446744073709551472#64 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 18 = dst ∧ t.regs 23 = cell ∧
      Changes (spots sp writerSlots) m t.mem ∧ Slots t.mem sp (writerSaved r guard back)) := by
  obtain ⟨linked, ex⟩ := linked
  rw [show coreRV64ScriptNumBase = coreRV64ScriptNumBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  rv_steps 15 linked ex room' [top, writerGuard, at_, value, link, seen.slot, seen.value,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap] 48
  exact ⟨_, .refl, rfl, at_, rfl, rfl, rfl, rfl, rfl, by rv_spots, by writer_saved [link]⟩

/-- The empty result is written. -/
theorem writerEmpty (linked : WriterLinked p m) (at_ : r 10 = dst)
    (write : Span p.writable dst 24) (level : dst.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 48, r, m⟩ (fun t =>
      t.pc = coreRV64ScriptNumBase + 60 ∧ t.regs = r ∧
      Changes [(dst, 24)] m t.mem ∧ readLE t.mem dst 8 = 0 ∧ readLE t.mem (dst + 8#64) 8 = 0 ∧
      readLE t.mem (dst + 16#64) 8 = 0) := by
  obtain ⟨linked, ex⟩ := linked
  have w8 := field_access write level 8#64 8 (by decide) (by decide)
  have w16 := field_access write level 16#64 8 (by decide) (by decide)
  have w0 := first_access write level 8 (by decide) (by decide)
  rv_steps 3 linked ex linked [at_] 60
  refine ⟨_, .refl, rfl, rfl, by rv_fields, ?_, ?_, ?_⟩ <;> rv_norm [at_]

/-- The epilogue. -/
theorem writerLeave (linked : WriterLinked p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp + 18446744073709551472#64) (gp : r 3 = g 3) (tp : r 4 = g 4)
    (cell_ : r 23 = cell) (even : back.toNat % 2 = 0)
    (saves : Slots m sp (writerSaved g guard back)) (top' : g 2 = sp) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 60, r, m⟩ (fun t => t.pc = back ∧
      (∀ j ∈ 2 :: saved, t.regs j = g j) ∧ t.mem = m) := by
  obtain ⟨linked, ex⟩ := linked
  simp only [Slots, writerSaved, List.forall_mem_cons] at saves
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := saves
  have g2 := seen.read
  rv_steps 2 linked ex room' [top, cell_, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
    s13, seen.value, bne, beq_self_eq_true]
  refine ⟨_, .refl, even_link even, ?_, rfl⟩
  simp [saved, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval
