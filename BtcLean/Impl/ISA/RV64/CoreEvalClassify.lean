import BtcLean.Impl.ISA.RV64.CoreEvalFetch
import BtcLean.Impl.ISA.RV64.CoreEvalTests

/-!
  # The checks after a token has been read on RV64

  A failed read, a payload of more than 520 bytes and the 202nd counted
  opcode each store an error code and leave the loop. In a tapscript no
  opcode is counted.

  Checked claims:
  * Each failing path ends at the common exit with the result zero and
    both pointers of the alternative stack in their registers.
  * `tokenUncounted`, `tokenCounted`, `tokenTap`: a payload of at most 520
    bytes leads to the next test.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp err a v altHi altLo : Word} {r : Nat → Word}
  {n op count : Nat}

/-- The register part of a failure: the common exit with the result false. -/
def FailedAt (r : Nat → Word) (altHi altLo : Word) (m : Memory) (t : State) : Prop :=
  t.pc = evalEntry + 538 ∧ (∀ j ∈ [2, 3, 4], t.regs j = r j) ∧ t.regs 25 = altHi ∧
    t.regs 26 = altLo ∧ t.regs 8 = 0 ∧ t.mem = m

/-- The two results of the reader are different. -/
private theorem one : ((1#64 : Word) == 0#64) = false := rfl

/-- The reader failed. -/
theorem tokenFailed (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (value : r 10 = 0) (errAt : r 19 = err)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 400, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 15)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 400 = Piece.loop.base + 164 by decide]
  have null : (err == 0#64) = false := by simpa using some
  rv_steps 4 linked ex room [top, value, errAt, first, last, null, beq_self_eq_true] 302
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The payload is too long. -/
theorem tokenLong (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (value : r 10 = 1)
    (begin_ : readLE m (sp + 312#64) 8 = a) (stop : readLE m (sp + 320#64) 8 = a + word n)
    (long : 520 < n) (fit : n < 2 ^ 32) (errAt : r 19 = err)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 400, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 5)) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 400 = Piece.loop.base + 164 by decide]
  have null : (err == 0#64) = false := by simpa using some
  rv_steps 3 linked ex room [top, value, one, begin_, stop, X86.Counts.span, X86.Counts.distance,
    X86.Counts.value (n := n) (by omega), show ¬n ≤ 520 by omega]
  refine enterPiece .sizes 0 whole (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  rv_steps 3 code exT room [top, errAt, first, last, null, bne]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- An opcode up to 96 is not counted. -/
theorem tokenUncounted (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (value : r 10 = 1)
    (begin_ : readLE m (sp + 312#64) 8 = a) (stop : readLE m (sp + 320#64) 8 = a + word n)
    (short : n ≤ 520) (code : readLE m (sp + 204#64) 4 = word op) (low : op ≤ 96)
    (version : r 22 = v) (old : v = 0 ∨ v = 1) :
    CheckedArrives p ⟨evalEntry + 400, r, m⟩ (fun t =>
      t.pc = evalEntry + 828 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 11 = word op ∧
      t.regs 15 = word op ∧ t.regs 8 = 1 ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 400 = Piece.loop.base + 164 by decide]
  have ecdsa : v.toNat ≤ 1 := by rcases old with rfl | rfl <;> decide
  rv_steps 4 linked ex room [top, value, one, begin_, stop, X86.Counts.span, X86.Counts.distance,
    X86.Counts.value (n := n) (by omega), short, code, version, ecdsa,
    X86.Counts.signed (n := op) (by omega), signedUpTo (n := op) (k := 96) (by omega) (by decide),
    low] 592
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl⟩

/-- Any other opcode is counted. -/
theorem tokenCounted (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (value : r 10 = 1)
    (begin_ : readLE m (sp + 312#64) 8 = a) (stop : readLE m (sp + 320#64) 8 = a + word n)
    (short : n ≤ 520) (code : readLE m (sp + 204#64) 4 = word op) (big : 96 < op)
    (byte : op < 256) (version : r 22 = v) (old : v = 0 ∨ v = 1)
    (counted : readLE m (sp + 72#64) 8 = word count) (few : count < 1000) :
    CheckedArrives p ⟨evalEntry + 400, r, m⟩ (fun t =>
      t.pc = evalEntry + 734 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 11 = word op ∧
      t.regs 14 = word (count + 1) ∧ t.regs 8 = 1 ∧
      t.mem = storeLE 8 m (sp + 72#64) (word (count + 1))) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 400 = Piece.loop.base + 164 by decide]
  have ecdsa : v.toNat ≤ 1 := by rcases old with rfl | rfl <;> decide
  rv_steps 5 linked ex room [top, value, one, begin_, stop, X86.Counts.span, X86.Counts.distance,
    X86.Counts.value (n := n) (by omega), short, code, version, ecdsa, counted,
    X86.Counts.signed (n := op) (by omega), signedUpTo (n := op) (k := 96) (by omega) (by decide),
    show ¬op ≤ 96 by omega, addSigned (n := count) (k := 1) (by omega)] 498
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl⟩

/-- A tapscript counts no opcode. -/
theorem tokenTap (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (value : r 10 = 1)
    (begin_ : readLE m (sp + 312#64) 8 = a) (stop : readLE m (sp + 320#64) 8 = a + word n)
    (short : n ≤ 520) (code : readLE m (sp + 204#64) 4 = word op) (byte : op < 256)
    (version : r 22 = 3#64) :
    CheckedArrives p ⟨evalEntry + 400, r, m⟩ (fun t =>
      t.pc = evalEntry + 432 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 11 = word op ∧
      t.regs 8 = 1 ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 400 = Piece.loop.base + 164 by decide]
  have tap : ((3#64 : Word).toNat ≤ 1) = False := by decide
  rv_steps 3 linked ex room [top, value, one, begin_, stop, X86.Counts.span, X86.Counts.distance,
    X86.Counts.value (n := n) (by omega), short, code, version, tap,
    X86.Counts.signed (n := op) (by omega)] 196
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

/-- More than 201 opcodes are too many. -/
private theorem many : ((202#64 : Word).toInt ≤ (201#64 : Word).toInt) = False := by decide

/-- The 202nd counted opcode leaves the loop. -/
theorem tokenMany (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (counted : r 14 = 202#64) (errAt : r 19 = err)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 734, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 6)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 734 = Piece.loop.base + 498 by decide]
  have null : (err == 0#64) = false := by simpa using some
  rv_steps 4 linked ex room [top, counted, many, errAt, first, last, null] 302
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
