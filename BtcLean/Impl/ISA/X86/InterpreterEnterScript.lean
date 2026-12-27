import BtcLean.Impl.ISA.X86.InterpreterEnterCode

/-!
  # EvalScript reads its script object on x86-64

  The prologue first records that the signature version is one of the two for
  ECDSA. It then finds the script bytes, either in the object or behind its
  pointer, and clears the payload and the alternative stack.

  Checked claims:
  * Both forms of script storage give the same local variables.
  * A script of at most 10000 bytes passes the size check.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err v script data : Word} {r : Nat → Word}
  {f : Flags} {n : Nat}

/-- The low byte of the test is one. -/
private theorem lowOne (x w : Word) : ((x &&& ~~~255#64 ||| 1#64 |||
    (w &&& ~~~255#64 ||| 0#64) &&& 255#64).truncate 8).zeroExtend 64 = 1#64 := by
  bv_decide

/-- So the test passes. -/
private theorem passes (x w : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (x &&& ~~~255#64 ||| 1#64 |||
      (w &&& ~~~255#64 ||| 0#64) &&& 255#64)))) == 0#64) = false := by
  bv_decide

/-- For a tapscript the second test sets the byte. -/
private theorem lowTap (x w : Word) : ((x &&& ~~~255#64 ||| 0#64 |||
    (w &&& ~~~255#64 ||| 1#64) &&& 255#64).truncate 8).zeroExtend 64 = 1#64 := by
  bv_decide

/-- So this test passes too. -/
private theorem passesTap (x w : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (x &&& ~~~255#64 ||| 0#64 |||
      (w &&& ~~~255#64 ||| 1#64) &&& 255#64)))) == 0#64) = false := by
  bv_decide

/-- The version is stored again, with the flag for the versions of scripts. -/
def Stored (p : Permissions) (m : Memory) (fs sp v : Word) (r : Nat → Word) (f : Flags) : Prop :=
  CheckedArrives p ⟨evalEntry + 166, r, f, m, fs⟩ (fun t =>
    t.pc = evalEntry + 204 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
    t.regs 12 = r 12 ∧ Changes (spots sp [(168#64, 4), (66#64, 1)]) m t.mem ∧
    Cells t.mem sp [(168#64, 4, v), (66#64, 1, 1)])

/-- The two ECDSA versions. -/
private theorem versionOld (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (version : readLE m (sp + 172#64) 4 = v)
    (known : v = 0 ∨ v = 1) : Stored p m fs sp v r f := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  rw [Stored, show evalEntry + 166 = Piece.start.base + 166 by decide]
  rcases known with rfl | rfl
  all_goals
    x86_steps 3 linked ex room [frame, version, passes, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl,
      by dsimp only; spot_changes, ?_⟩
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨by decide, lowOne _ _⟩

/-- The version of tapscript. -/
private theorem versionTap (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (version : readLE m (sp + 172#64) 4 = v)
    (known : v = 3) : Stored p m fs sp v r f := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  rw [Stored, show evalEntry + 166 = Piece.start.base + 166 by decide]
  subst known
  x86_steps 3 linked ex room [frame, version, passesTap, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl,
    by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨by decide, lowTap _ _⟩

/-- The first test accepts all three versions of scripts. -/
theorem enterVersion (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (version : readLE m (sp + 172#64) 4 = v)
    (known : v = 0 ∨ v = 1 ∨ v = 3) : Stored p m fs sp v r f := by
  rcases known with is | is | is
  · exact versionOld linked room frame version (.inl is)
  · exact versionOld linked room frame version (.inr is)
  · exact versionTap linked room frame version is

/-- The local variables that describe the script. -/
def scriptCells (data : Word) (n : Nat) : List (Word × Nat × Word) :=
  [(88#64, 8, data), (144#64, 8, data + word n), (184#64, 8, data), (288#64, 8, 0), (296#64, 8, 0),
    (304#64, 8, 0), (320#64, 8, 0), (328#64, 8, 0), (336#64, 8, 0)]

/-- Their slots. -/
def scriptSlots : List (Word × Nat) :=
  [(88#64, 8), (144#64, 8), (184#64, 8), (288#64, 24), (320#64, 24)]

/-- The length behind a pointer is stored with an offset of 29. -/
private theorem lengthWord (small : n ≤ 4000000) : BitVec.signExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (word (n + 29) + 18446744073709551587#64)))) =
    word n := by
  have bound : word n < 4000001#64 := by
    rw [BitVec.lt_def, Counts.value (by omega)]
    change n < 4000001
    omega
  rw [← Counts.add]
  generalize word n = x at bound ⊢
  change _ = x
  rw [show word 29 = 29#64 from rfl]
  bv_decide

/-- One passed test is enough for the size check. -/
private theorem allowed (x y b : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (x &&& ~~~255#64 ||| 1#64 ||| (y &&& ~~~255#64 ||| b))))))) == 0#64) = false := by
  bv_decide

/-- The size of a tapscript does not matter. -/
private theorem allowedTap (x y a : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (x &&& ~~~255#64 ||| a ||| (y &&& ~~~255#64 ||| 1#64))))))) == 0#64) = false := by
  bv_decide

/-- The bytes of the script are found. Only a tapscript may have more than
10000 bytes. -/
theorem enterScript (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (obj : r 12 = script) (read : UserSpan p.readable script 32)
    (object : Core.Storage m script data n) (small : n ≤ 4000000)
    (version : readLE m (sp + 168#64) 4 = v) (known : v = 0 ∨ v = 1 ∨ v = 3)
    (short : v ≠ 3#64 → n ≤ 10000)
    (errAt : readLE m (sp + 152#64) 8 = err) (some : err ≠ 0) :
    CheckedArrives p ⟨evalEntry + 204, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 335 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ Changes (spots sp scriptSlots) m t.mem ∧
      Cells t.mem sp (scriptCells data n)) := by
  have whole := linked
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  have null : (err == 0#64) = false := by simpa using some
  have r28 := read.field 28 4 (by decide)
  have r0 : UserSpan p.readable script 8 := by simpa using read.field 0 8 (by decide)
  rw [show evalEntry + 204 = Piece.start.base + 204 by decide]
  have low28 : BitVec.zeroExtend 64 (BitVec.truncate 32 28#64) = 28#64 := by decide
  rcases object with ⟨size, inline, rfl⟩ | ⟨size, ptr⟩
  · replace size : readLE m (script + 28#64) 4 = word n := size
    have low := Counts.low (n := n) (by omega)
    have test : (decide ((word n).toNat < (28#64).toNat) || word n == 28#64) = true := by
      rw [Counts.value (by omega)]
      rcases Nat.lt_or_eq_of_le inline with lt | rfl
      · rw [decide_eq_true (show n < (28#64).toNat from lt), Bool.true_or]
      · decide
    x86_steps 1 linked ex room [obj, size, low, low28, test, ↓reduceIte]
    refine enterPiece .loop 318 whole (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    x86_steps 8 code exT room [frame, obj, errAt, null, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, obj,
      by dsimp only; spot_changes, ?_⟩
    simp only [Cells, scriptCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    stack_reads
    simp only [BitVec.add_comm script, BitVec.ofNat_eq_ofNat, and_self]
  · replace size : readLE m (script + 28#64) 4 = word (n + 29) := size
    have low := Counts.low (n := n + 29) (by omega)
    have test : (decide ((word (n + 29)).toNat < (28#64).toNat) || word (n + 29) == 28#64) =
        false := by
      have value : (word (n + 29)).toNat = n + 29 := Counts.value (by omega)
      have other : word (n + 29) ≠ 28#64 := fun eq => by
        have := congrArg BitVec.toNat eq
        rw [value] at this
        change n + 29 = 28 at this
        omega
      rw [value, decide_eq_false (show ¬n + 29 < (28#64).toNat from by
        change ¬n + 29 < 28
        omega), Bool.false_or]
      simpa using other
    by_cases tap : v = 3#64
    · subst tap
      have over : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (3#64 : Word))).toNat <
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : Word))).toNat) ||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (3#64 : Word)) ==
            BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = false := by decide
      x86_steps 10 linked ex room [frame, obj, size, ptr, errAt, null, low, low28, test, version,
        over, Bool.not_false, allowedTap, lengthWord small, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, obj,
        by dsimp only; spot_changes, ?_⟩
      simp only [Cells, scriptCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true]
      stack_reads
      simp only [BitVec.ofNat_eq_ofNat, and_self]
    have few := short tap
    have upTo : (decide ((word (n + 29)).toNat < (BitVec.zeroExtend 64
        (BitVec.truncate 32 10029#64)).toNat) ||
        word (n + 29) == BitVec.zeroExtend 64 (BitVec.truncate 32 10029#64)) = true := by
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 10029#64) = 10029#64 by decide,
        Counts.value (by omega)]
      rcases Nat.lt_or_eq_of_le few with lt | rfl
      · rw [decide_eq_true (show n + 29 < (10029#64).toNat from by
          change n + 29 < 10029
          omega), Bool.true_or]
      · decide
    x86_steps 10 linked ex room [frame, obj, size, ptr, errAt, null, low, low28, test, upTo,
      allowed, lengthWord small, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, obj,
      by dsimp only; spot_changes, ?_⟩
    simp only [Cells, scriptCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    stack_reads
    simp only [BitVec.ofNat_eq_ofNat, and_self]

/-- A block outside the stack is apart from each slot. -/
theorem slotAway {b : Word} {w n : Nat}
    (away : DisjointRead b w (sp - BitVec.ofNat 64 65760) (65760 + 1856)) (o : Word)
    (fit : (o + BitVec.ofNat 64 65760).toNat + n ≤ 65760 + 1856) :
    DisjointRead b w (sp + o) n := by
  have gap := away.field (o + BitVec.ofNat 64 65760).toNat n fit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    show sp - BitVec.ofNat 64 65760 + (o + BitVec.ofNat 64 65760) = sp + o by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm o, ← BitVec.add_assoc (-_),
        BitVec.add_left_neg, BitVec.zero_add]] at gap

end BtcLean.Impl.ISA.X86.Interpreter
