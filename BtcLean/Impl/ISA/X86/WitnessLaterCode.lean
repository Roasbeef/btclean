import BtcLean.Impl.ISA.X86.WitnessAnchorCode
import BtcLean.Impl.ISA.X86.WitnessLaterPieces
import BtcLean.Impl.ISA.X86.WitnessProgramEnter

/-!
  # The tests on a program without a rule on x86-64

  VerifyWitnessProgram accepts a witness program without a rule. Outside P2SH
  it first asks IsPayToAnchor, but the answer changes nothing.

  Checked claims:
  * With the flag for upgradable witness programs off, every path leads to the
    exit with success.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Later

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err obj ptr flags : Word} {r : Nat → Word}
  {f : Flags} {v n : Nat} {wrapped : Bool}

/-- The argument for P2SH and one flag are left to test. -/
private theorem routeFlag (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (word_ : readLE m (sp + 52#64) 4 = flags)
    (off : flags &&& 4096#64 = 0) :
    CheckedArrives p ⟨programEntry + 258, r, f, m, fs⟩ (fun t => t.pc = programEntry + 520 ∧
      t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  refine enterPiece .route 18 linked (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  have clear : ((flags &&& 4096#64).truncate 32).zeroExtend 64 = 0#64 := by rw [off]; decide
  x86_steps 1 linked ex room [frame, word_, clear, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The same tests with the argument for P2SH. -/
private theorem routeNested (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (word_ : readLE m (sp + 52#64) 4 = flags)
    (off : flags &&& 4096#64 = 0) (nested : (r 15).truncate 8 = if wrapped then 1#8 else 0#8) :
    CheckedArrives p ⟨programEntry + 249, r, f, m, fs⟩ (fun t =>
      t.pc = (if wrapped then programEntry + 520 else programEntry + 480) ∧ t.fsBase = fs ∧
      t.regs = r ∧ t.mem = m) := by
  have whole := linked
  refine enterPiece .route 9 linked (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  cases wrapped
  · have none : (((if false = true then 1#8 else 0#8).signExtend 64).truncate 32).zeroExtend 64 ==
        0#64 := by decide
    x86_steps 1 linked ex room [nested, none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · have one : ((((if True then 1#8 else 0#8).signExtend 64).truncate 32).zeroExtend 64 ==
        0#64) = false := by decide
    x86_steps 1 linked ex room [nested, one, Bool.false_eq_true, ↓reduceIte]
    rw [show Piece.route.base + 18#64 = programEntry + 258 by decide]
    exact routeFlag whole room frame word_ off

/-- A version above 0 leads to the test for an anchor, or straight to the exit
inside P2SH. -/
theorem laterRoute (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (version : r 7 = word v) (some : v ≠ 0) (few : v < 2 ^ 32)
    (nested : (r 15).truncate 8 = if wrapped then 1#8 else 0#8)
    (free : ¬(v = 1 ∧ n = 32 ∧ wrapped = false))
    (slot : readLE m (sp + 56#64) 8 = obj) (read : UserSpan p.readable obj 16)
    (first : readLE m obj 8 = ptr) (last : readLE m (obj + 8#64) 8 = ptr + word n)
    (small : n < 2 ^ 32) (word_ : readLE m (sp + 52#64) 4 = flags) (off : flags &&& 4096#64 = 0) :
    CheckedArrives p ⟨programEntry + 183, r, f, m, fs⟩ (fun t =>
      t.pc = (if wrapped then programEntry + 520 else programEntry + 480) ∧ t.fsBase = fs ∧
      (∀ j, j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧ t.mem = m) := by
  have whole := linked
  have finish {g : Nat → Word} {f' : Flags} (same : ∀ j, j ≠ 1 → j ≠ 2 → g j = r j) :
      CheckedArrives p ⟨programEntry + 249, g, f', m, fs⟩ (fun t =>
        t.pc = (if wrapped then programEntry + 520 else programEntry + 480) ∧ t.fsBase = fs ∧
        (∀ j, j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧ t.mem = m) := by
    obtain ⟨user, t, path, pc, tls, regs, mem⟩ := routeNested (r := g) (f := f') (fs := fs) whole
      room ((same 5 (by decide) (by decide)).trans frame) word_ off
      ((congrArg (·.truncate 8) (same 15 (by decide) (by decide))).trans nested)
    exact ⟨user, t, path, pc, tls, fun j one two => (congrFun regs j).trans (same j one two), mem⟩
  have ex := (Program.linkedPiece linked .start).2
  replace linked := (Program.linkedPiece linked .start).1
  simp only [Program.Piece.image] at linked ex
  rw [show programEntry + 183 = Program.Piece.start.base + 183 by decide]
  have o0 : UserSpan p.readable obj 8 := read.head 8 (by decide)
  have o8 : UserSpan p.readable (obj + 8#64) 8 := read.at_ 8 8 (by decide)
  have low := Counts.low (n := v) few
  have zero : (word v == 0#64) = false :=
    (Counts.same (n := v) (k := 0) (by omega) (by decide)).trans (decide_eq_false some)
  have unit : ((1#64).truncate 32).zeroExtend 64 = 1#64 := by decide
  have one : (word v == 1#64) = decide (v = 1) := Counts.same (by omega) (by decide)
  have full : (word n == 32#64) = decide (n = 32) := Counts.same (by omega) (by decide)
  x86_steps 1 linked ex room [version, low, zero, Bool.not_false, ↓reduceIte]
  refine enterPiece .route 0 whole (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  by_cases first_ : v = 1
  · x86_steps 1 linked ex room [version, low, unit, one, first_, decide_true, ↓reduceIte]
    refine enterPiece .form 0 whole (by decide) fun linked ex => ?_
    simp only [Piece.image] at linked ex
    by_cases size : n = 32
    · have same : (word 32 == 32#64) = true := by decide
      x86_steps 1 linked ex room [frame, slot, first, last, Counts.distance, size, same,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain rfl : wrapped = true := by
        cases wrapped
        · exact absurd ⟨first_, size, rfl⟩ free
        · rfl
      have one : ((((if True then 1#8 else 0#8).signExtend 64).truncate 32).zeroExtend 64 ==
          0#64) = false := by decide
      x86_steps 1 linked ex room [nested, one, Bool.not_false, ↓reduceIte]
      rw [show Piece.form.base + 18446744073709551474#64 = programEntry + 258 by decide]
      obtain ⟨user, t, path, pc, tls, regs, mem⟩ := routeFlag (fs := fs) (f := Flags.logic false
        (BitVec.signExtend 64 1#8)) (r := put (put (put r 1 obj) 2 (ptr + word 32)) 2 (word 32))
        whole room (by simpa [put_apply] using frame) word_ off
      exact ⟨user, t, path, pc, tls, fun j one two => by simp [regs, put_apply, one, two], mem⟩
    · x86_steps 1 linked ex room [frame, slot, first, last, Counts.distance, full, size,
        decide_false, Bool.not_false, ↓reduceIte]
      rw [show Piece.form.base + 18446744073709551465#64 = programEntry + 249 by decide]
      exact finish (fun j one two => by simp [put_apply, one, two])
  · x86_steps 1 linked ex room [version, low, unit, one, first_, decide_false,
      Bool.false_eq_true, ↓reduceIte] 9
    rw [show Piece.route.base + 9#64 = programEntry + 249 by decide]
    exact finish fun _ _ _ => rfl

/-- IsPayToAnchor is called for the program. The version is already in
place. -/
theorem laterCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (slot : readLE m (sp + 56#64) 8 = obj) :
    CheckedArrives p ⟨programEntry + 480, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m anchorEntry (programEntry + 492) t ∧ t.regs 6 = obj) := by
  refine enterPiece .accept 0 linked (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  x86_steps 1 linked ex room [top, frame, slot]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [linkSlot_eq]
    rfl
  · rw [linkSlot_eq]
    rfl
  · simp [calleeSaved, put_apply]
  · simp [put_apply]

/-- The function goes to its exit with success. -/
structure LaterDone (r : Nat → Word) (m : Memory) (fs sp : Word) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = programEntry + 300
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The registers. -/
  regs : ∀ j, j ≠ 0 → t.regs j = r j
  /-- The size of the local script. -/
  size : t.regs 0 = 0
  /-- The stores. -/
  mem : Changes (spots sp [(56#64, 1)]) m t.mem
  /-- The result. -/
  value : readLE t.mem (sp + 56#64) 1 = 1

/-- The result is success. -/
theorem laterAccept (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (size : readLE m (sp + 140#64) 4 = 0) :
    CheckedArrives p ⟨programEntry + 520, r, f, m, fs⟩ (LaterDone r m fs sp) := by
  refine enterPiece .accept 40 linked (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  x86_steps 2 linked ex room [frame, size]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j some => by simp [put_apply, some], rfl, by spot_changes, StackReads.one ..⟩

/-- The answer for an anchor changes nothing. -/
theorem laterAnswer (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (size : readLE m (sp + 140#64) 4 = 0)
    (word_ : readLE m (sp + 52#64) 4 = flags) (off : flags &&& 4096#64 = 0)
    (answer : (r 0).truncate 8 = 0#8 ∨ (r 0).truncate 8 = 1#8) :
    CheckedArrives p ⟨programEntry + 492, r, f, m, fs⟩ (LaterDone r m fs sp) := by
  have whole := linked
  refine enterPiece .accept 12 linked (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  have keep : Changes (spots sp [(56#64, 1)]) m (storeLE 1 m (sp + 56#64) (r 0)) := by
    spot_changes
  have other (o : Word) (n : Nat) (gap : SlotsApart (56#64, 1) (o, n)) :
      readLE (storeLE 1 m (sp + 56#64) (r 0)) (sp + o) n = readLE m (sp + o) n :=
    keep.read (.single gap.spots.reads)
  rcases answer with zero | one
  · have test : (((0#8).signExtend 64).truncate 32).zeroExtend 64 == 0#64 := by decide
    x86_steps 2 linked ex room [frame, zero, test, ↓reduceIte]
    rw [show Piece.accept.base + 18446744073709551394#64 = programEntry + 258 by decide]
    have linked := whole.slots room keep (by decide)
    obtain ⟨user, t, path, pc, tls, regs, mem⟩ := routeFlag (r := r) (fs := fs)
      (f := Flags.logic false ((0#8).signExtend 64)) linked room frame
      ((other _ _ (by decide)).trans word_) off
    obtain ⟨pcT, g, f', m', fs'⟩ := t
    dsimp only at pc tls regs mem
    subst pc tls regs mem
    obtain ⟨user', w, path', done⟩ := laterAccept (f := f') (fs := fs') linked room frame
      ((other _ _ (by decide)).trans size)
    exact ⟨user, w, path.trans path', done.pc, done.tls, done.regs, done.size,
      keep.trans done.mem, done.value⟩
  · have test : ((((1#8).signExtend 64).truncate 32).zeroExtend 64 == 0#64) = false := by decide
    x86_steps 2 linked ex room [frame, one, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [frame, other _ _ (show SlotsApart (56#64, 1) (140#64, 4) by decide),
      size]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j some => by simp [put_apply, some], rfl, keep, ?_⟩
    exact (StackReads.one ..).trans (by rw [one]; rfl)

end BtcLean.Impl.ISA.X86.Witness
