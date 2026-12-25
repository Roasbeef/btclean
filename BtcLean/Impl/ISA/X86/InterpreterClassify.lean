import BtcLean.Impl.ISA.X86.InterpreterFetch

/-!
  # The checks after a token has been read on x86-64

  A failed read, a payload of more than 520 bytes and the 202nd counted
  opcode each store an error code and leave the loop. An opcode that is not
  counted goes on if the current branch runs. In a tapscript no opcode is
  counted.

  Checked claims:
  * Each failing path ends at the common exit with the result zero and
    both pointers of the alternative stack in their registers.
  * `tokenUncounted`, `tokenCounted`, `tokenTap`: a payload of at most 520
    bytes leads to the next test.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err a v c altHi altLo : Word}
  {r : Nat → Word} {f : Flags} {n op count : Nat} {live : Bool}

/-- The register part of a failure: the common exit with the result false.
The upper part of R14 is not cleared on every path. -/
def FailedAt (fs sp script altHi altLo : Word) (m : Memory) (t : State) : Prop :=
  t.pc = evalEntry + 1344 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
  t.regs 12 = script ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ (t.regs 14).truncate 8 = 0#8 ∧
  t.mem = m

/-- The Boolean result of the reader. -/
private theorem refused : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 0#64))) == 0#64) = true := by decide

private theorem accepted : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 1#64))) == 0#64) = false := by decide

/-- The signed test of a small count against a small bound. -/
theorem signedUpTo {k : Nat} (small : n < 2 ^ 31) (bound : k < 2 ^ 31) :
    decide (((word n).truncate 32).toInt ≤ ((BitVec.ofNat 64 k).truncate 32).toInt) =
      decide (n ≤ k) := by
  have low {x : Nat} (lt : x < 2 ^ 31) : ((BitVec.ofNat 64 x).truncate 32).toNat = x := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [word, BitVec.toInt_eq_toNat_of_lt (by rw [low small]; omega),
    BitVec.toInt_eq_toNat_of_lt (by rw [low bound]; omega), low small, low bound]
  simp

/-- The strict form of the same test. -/
theorem signedOver {k : Nat} (small : n < 2 ^ 31) (bound : k < 2 ^ 31) :
    decide (((BitVec.ofNat 64 k).truncate 32).toInt < ((word n).truncate 32).toInt) =
      decide (k < n) := by
  have := signedUpTo small bound
  rw [decide_eq_decide] at this ⊢
  exact lt_iff_lt_of_le_iff_le this

/-- The comparison of the slot for the first false conditional with the
value for none. -/
abbrev noneClosed (c : Word) : Bool := BitVec.zeroExtend 64 (BitVec.truncate 32 c) ==
  BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)

/-- Both ECDSA versions pass the unsigned test. -/
private theorem ecdsa (old : v = 0 ∨ v = 1) : (decide ((BitVec.zeroExtend 64
    (BitVec.truncate 32 v)).toNat < (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 v) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = true := by
  rcases old with rfl | rfl <;> decide

/-- The reader failed. -/
theorem tokenFailed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : r 0 = 0)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 533, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 15)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 533 = Piece.loop.base + 43 by decide]
  have null : (err == 0#64) = false := by simpa using some
  x86_steps 4 linked ex room [top, frame, value, errAt, first, last, null, refused,
    Bool.false_eq_true, ↓reduceIte] 854
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- The payload is too long. -/
theorem tokenLong (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : r 0 = 1)
    (begin_ : readLE m (sp + 288#64) 8 = a) (stop : readLE m (sp + 296#64) 8 = a + word n)
    (long : 520 < n) (fit : n < 2 ^ 32)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 533, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 5)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 533 = Piece.loop.base + 43 by decide]
  have null : (err == 0#64) = false := by simpa using some
  have over : (decide (n < (520#64).toNat) || word n == 520#64) = false := by
    rw [Counts.upTo (k := 520) (by omega) (by decide)]
    simpa using long
  x86_steps 5 linked ex room [top, frame, value, begin_, stop,
    errAt, first, last, null, accepted,
    Bool.false_eq_true, ↓reduceIte, Counts.span, Counts.distance,
    Counts.value (n := n) (by omega),    over, Bool.not_false] 854
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- An opcode up to OP_16 is not counted. It is skipped if a conditional is
closed. -/
theorem tokenUncounted (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : r 0 = 1)
    (begin_ : readLE m (sp + 288#64) 8 = a) (stop : readLE m (sp + 296#64) 8 = a + word n)
    (short : n ≤ 520) (code : readLE m (sp + 180#64) 4 = word op) (small : op ≤ 96)
    (version : readLE m (sp + 168#64) 4 = v) (old : v = 0 ∨ v = 1)
    (enabled : readLE m (sp + 112#64) 4 = c) (test : noneClosed c = live) :
    CheckedArrives p ⟨evalEntry + 533, r, f, m, fs⟩ (fun t =>
      t.pc = (if live then evalEntry + 1261 else evalEntry + 638) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12 ∧ t.regs 13 = 1 ∧ t.regs 6 = word op ∧
      t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 533 = Piece.loop.base + 43 by decide]
  have under : (decide (n < (520#64).toNat) || word n == 520#64) = true := by
    rw [Counts.upTo (k := 520) (by omega) (by decide)]
    simpa using short
  x86_steps 5 linked ex room [top, frame, value, begin_, stop, code, version, ecdsa old, enabled,
    Counts.low (n := op) (by omega),
    signedUpTo (n := op) (k := 96) (by omega) (by decide), show op ≤ 96 by omega,
    decide_false, decide_true, accepted, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    Counts.span, Counts.distance, Counts.value (n := n) (by omega), under, Bool.not_true] 758
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 c) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)) = live from test]
  cases live <;>
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl⟩

/-- Any other opcode is counted. -/
theorem tokenCounted (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : r 0 = 1)
    (begin_ : readLE m (sp + 288#64) 8 = a) (stop : readLE m (sp + 296#64) 8 = a + word n)
    (short : n ≤ 520) (code : readLE m (sp + 180#64) 4 = word op) (big : 96 < op)
    (byte : op < 256)
    (version : readLE m (sp + 168#64) 4 = v) (old : v = 0 ∨ v = 1)
    (counted : readLE m (sp + 100#64) 4 = word count) :
    CheckedArrives p ⟨evalEntry + 533, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1008 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = 1 ∧ t.regs 6 = word op ∧
      t.mem = storeLE 4 m (sp + 100#64) (word (count + 1))) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 533 = Piece.loop.base + 43 by decide]
  have under : (decide (n < (520#64).toNat) || word n == 520#64) = true := by
    rw [Counts.upTo (k := 520) (by omega) (by decide)]
    simpa using short
  x86_steps 5 linked ex room [top, frame, value, begin_, stop, code, version, ecdsa old,
    Counts.low (n := op) (by omega), signedUpTo (n := op) (k := 96) (by omega) (by decide),
    show ¬op ≤ 96 by omega, decide_false, counted, accepted, Bool.false_eq_true, ↓reduceIte,
    Counts.span, Counts.distance, Counts.value (n := n) (by omega), under, Bool.not_true] 518
  have slot := room.store 100#64 4 (by decide)
  refine ⟨⟨room.load _ _ (by decide), slot⟩, ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    congrArg (storeLE 4 m _) (Counts.add count 1)⟩

/-- A tapscript counts no opcode. -/
theorem tokenTap (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : r 0 = 1)
    (begin_ : readLE m (sp + 288#64) 8 = a) (stop : readLE m (sp + 296#64) 8 = a + word n)
    (short : n ≤ 520) (code : readLE m (sp + 180#64) 4 = word op) (byte : op < 256)
    (version : readLE m (sp + 168#64) 4 = 3#64) :
    CheckedArrives p ⟨evalEntry + 533, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 589 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = 1 ∧ t.regs 6 = word op ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 533 = Piece.loop.base + 43 by decide]
  have under : (decide (n < (520#64).toNat) || word n == 520#64) = true := by
    rw [Counts.upTo (k := 520) (by omega) (by decide)]
    simpa using short
  have tap : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (3#64 : Word))).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : Word))).toNat) ||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (3#64 : Word)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = false := by decide
  x86_steps 3 linked ex room [top, frame, value, begin_, stop, code, version, tap, accepted,
    Counts.low (n := op) (by omega), Bool.false_eq_true, ↓reduceIte, Counts.span, Counts.distance,
    Counts.value (n := n) (by omega), under, Bool.not_true]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl⟩

/-- The 202nd counted opcode leaves the loop. -/
theorem tokenMany (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (counted : readLE m (sp + 100#64) 4 = 202#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 1008, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 6)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1008 = Piece.loop.base + 518 by decide]
  have null : (err == 0#64) = false := by simpa using some
  have full : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 202#64))) == BitVec.zeroExtend 64 (BitVec.truncate 32 202#64)) =
      false := by decide
  x86_steps 4 linked ex room [top, frame, counted, errAt, first, last, null, full,
    Bool.false_eq_true, ↓reduceIte] 854
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
