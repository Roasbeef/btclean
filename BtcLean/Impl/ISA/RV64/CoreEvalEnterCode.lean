import BtcLean.Impl.ISA.RV64.CoreEvalCallData
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode
import BtcLean.Impl.ISA.RV64.CoreGuardLibrary

/-!
  # The prologue of EvalScript on RV64

  The function saves its registers and the stack guard and stores its
  arguments. It then asks for each of its four static vectors if the vector
  has been built.

  Checked claims:
  * Every saved word and every argument is in its slot.
  * Nothing outside the frame changes.
  * `askGuard`: a call for a vector that has been built returns zero.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp guard cell back g : Word} {r : Nat → Word}
  {lib : Library} {u : State} {post : State → Prop}

/-- The slots after the first stores. -/
def openedCells (r : Nat → Word) (guard : Word) : List (Word × Nat × Word) :=
  [(56#64, 8, r 12), (80#64, 8, r 15), (88#64, 8, r 13), (188#64, 4, r 14), (1624#64, 8, guard),
    (1640#64, 8, r 27), (1648#64, 8, r 26), (1656#64, 8, r 25), (1664#64, 8, r 24),
    (1672#64, 8, r 23), (1680#64, 8, r 22), (1688#64, 8, r 21), (1696#64, 8, r 20),
    (1704#64, 8, r 19), (1712#64, 8, r 18), (1720#64, 8, r 9), (1728#64, 8, r 8),
    (1736#64, 8, r 1)]

/-- The slots of these variables. -/
def openedSlots : List (Word × Nat) :=
  [(56#64, 8), (80#64, 16), (188#64, 4), (1624#64, 8), (1640#64, 104)]

/-- The registers and arguments are stored. The first guard is asked. -/
theorem enterSave (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp + 1744#64)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (version : r 14 = 0 ∨ r 14 = 1 ∨ r 14 = 3) :
    CheckedArrives p ⟨evalEntry, r, m⟩ (fun t =>
      t.pc = coreRV64GuardAcquireBase ∧ t.regs 1 = evalEntry + 102 ∧
      t.regs 10 = coreRV64ZeroGuard ∧ t.regs 2 = sp ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 9 = r 10 ∧ t.regs 18 = r 11 ∧ t.regs 19 = r 16 ∧
      Changes (spots sp openedSlots) m t.mem ∧ Cells t.mem sp (openedCells r guard)) := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry = Piece.start.base + 0 by decide]
  have at_ : Piece.start.base + 7060040#64 = guardSlot := by decide
  have s1 := seen.slotRead
  have s2 := seen.read
  rv_steps 19 linked ex room [top, at_, seen.slot, seen.value, X86.StackReads.foreign seen.gap,
    X86.StackReads.foreign seen.slotGap]
  refine ⟨_, .refl, by dsimp only; decide, rfl,
    (by decide : Piece.start.base + 7111032#64 = coreRV64ZeroGuard), rfl, rfl, rfl, rfl, rfl,
    rfl, by rv_spots, ?_⟩
  simp only [Cells, openedCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  rv_norm [and_self]
  rcases version with eq | eq | eq <;> rw [eq] <;> decide

/-- The function asks for the next static vector. -/
theorem enterNext {from_ : Word} (linked : Linked p m) (zero : r 10 = 0)
    (place : (from_, back, g) ∈ [(evalEntry + 102, evalEntry + 122, coreRV64OneGuard),
      (evalEntry + 122, evalEntry + 142, coreRV64FalseGuard),
      (evalEntry + 142, evalEntry + 232, coreRV64TrueGuard)]) :
    CheckedArrives p ⟨from_, r, m⟩ (fun t =>
      t.pc = coreRV64GuardAcquireBase ∧ t.regs 1 = back ∧ t.regs 10 = g ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at place
  rcases place with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [show evalEntry + 102 = Piece.start.base + 102 by decide]
    rv_steps 2 linked ex linked [zero, bne, beq_self_eq_true]
    exact ⟨_, .refl, by dsimp only; decide, rfl,
      (by decide : Piece.start.base + 7111048#64 = coreRV64OneGuard),
      by simp [saved, put_apply], rfl⟩
  · rw [show evalEntry + 122 = Piece.start.base + 122 by decide]
    rv_steps 2 linked ex linked [zero, bne, beq_self_eq_true]
    exact ⟨_, .refl, by dsimp only; decide, rfl,
      (by decide : Piece.start.base + 7111064#64 = coreRV64FalseGuard),
      by simp [saved, put_apply], rfl⟩
  · rw [show evalEntry + 142 = Piece.start.base + 142 by decide]
    rv_steps 2 linked ex linked [zero, beq_self_eq_true]
    exact ⟨_, .refl, by dsimp only; decide, rfl,
      (by decide : Piece.start.base + 7111072#64 = coreRV64TrueGuard),
      by simp [saved, put_apply], rfl⟩

/-- A call for a static vector that has been built returns zero and writes
nothing. -/
theorem askGuard (cover : lib.Covers (guardLibrary p)) (linked : Linked p u.mem)
    (pc : u.pc = coreRV64GuardAcquireBase) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (at_ : u.regs 10 = g) (set_ : readLE u.mem g 1 = 1) (read : Span p.readable g 1)
    (next : ∀ v, v.pc = back → v.regs 10 = 0 → (∀ j ∈ 2 :: saved, v.regs j = u.regs j) →
      v.mem = u.mem → Served p lib post v) : Served p lib post u := by
  refine .cover cover (s := u) ⟨pc, linked .guardAcquire, link ▸ even, at_ ▸ read, at_ ▸ set_⟩
    fun v reply => ?_
  obtain ⟨⟨pcV, top, kept⟩, mem, zero⟩ := reply
  exact next v (pcV.trans link) zero (List.forall_mem_cons.mpr ⟨top, kept⟩) mem

end BtcLean.Impl.ISA.RV64.CoreEval
