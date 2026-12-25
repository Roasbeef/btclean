import BtcLean.Impl.ISA.RV64.CoreEvalCallData
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode

/-!
  # EvalScript reads its script object on RV64

  After the guards the prologue looks at the signature version and finds the
  script bytes, either in the object or behind its pointer. It clears the
  payload and the alternative stack and writes a first status and two fields
  of the execution data.

  Checked claims:
  * Both forms of script storage give the same local variables.
  * A script of at most 10000 bytes passes the size check.
  * A longer script leads to the release of the payload with the status for
    the script size.
  * Outside the frame only the status and the execution data change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.beyond StackReads.beyondTop StackReads.foreign StackReads.foreignTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp err v script data exec flags stop : Word}
  {r : Nat → Word} {n : Nat}

/-- The length behind a pointer is stored with an offset of 29. -/
private theorem lengthWord (fits : n + 29 < 2 ^ 31) : BitVec.signExtend 64 (BitVec.truncate 32
    (word (n + 29) + 18446744073709551587#64)) = word n := by
  have bound : word n < 2147483619#64 := by
    rw [BitVec.lt_def, X86.Counts.value (by omega)]
    change n < 2147483619
    omega
  rw [← X86.Counts.add]
  generalize word n = x at bound ⊢
  change _ = x
  rw [show word 29 = 29#64 from rfl]
  bv_decide

/-- A short length has no high half. -/
private theorem shifted (small : n ≤ 28) : word n <<< 32 >>> 32 = word n := by
  have bound : word n < 29#64 := by
    rw [BitVec.lt_def, X86.Counts.value (by omega)]
    change n < 29
    omega
  generalize word n = x at bound ⊢
  bv_decide

/-- The registers that the rest of the prologue keeps. -/
def enterKept : List Nat := [2, 3, 4, 9, 18, 19]

/-- The version is one of the two for ECDSA, and the bytes of the script are
found. -/
theorem enterScript (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (zero : r 10 = 0) (version : readLE m (sp + 188#64) 4 = v) (old : v = 0 ∨ v = 1)
    (obj : r 18 = script) (read : Span p.readable script 32) (even : script.toNat % 8 = 0)
    (object : Core.Storage m script data n) (fits : n + 29 < 2 ^ 31) :
    CheckedArrives p ⟨evalEntry + 232, r, m⟩ (fun t =>
      t.pc = evalEntry + 284 ∧ (∀ j ∈ enterKept, t.regs j = r j) ∧ t.regs 21 = v ∧
      t.regs 22 = v ∧ t.regs 27 = data + word n ∧
      (∃ size < 2 ^ 31, (size ≤ 10029 ↔ n ≤ 10000) ∧ t.regs 15 = word size) ∧
      t.mem = storeLE 8 m (sp + 48#64) data) := by
  have whole := linked
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  have v28 := field_access read even 28#64 4 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  rw [show evalEntry + 232 = Piece.start.base + 232 by decide]
  rv_steps 1 linked ex room [zero, bne, beq_self_eq_true]
  refine enterPiece .loop 0 whole (by decide) fun code ex2 => ?_
  simp only [Piece.image] at code ex2
  have pass : decide (v.toNat ≤ 1) = true := by
    rcases old with rfl | rfl <;> decide
  have same : BitVec.signExtend 64 (BitVec.truncate 32 v) = v := by
    rcases old with rfl | rfl <;> decide
  rcases object with ⟨size, inline, rfl⟩ | ⟨size, ptr⟩
  · replace size : readLE m (script + 28#64) 4 = word n := size
    have sign := X86.Counts.signed (n := n) (by omega)
    have value : (word n).toNat = n := X86.Counts.value (by omega)
    rv_steps 4 code ex2 room [top, version, same, pass, obj, size, sign, value, inline,
      shifted inline] 48
    exact ⟨_, .refl, by dsimp only; decide, by simp [enterKept, put_apply], rfl, rfl, rfl,
      ⟨n, by omega, by omega, rfl⟩, rfl⟩
  · replace size : readLE m (script + 28#64) 4 = word (n + 29) := size
    have sign := X86.Counts.signed (n := n + 29) (by omega)
    have value : (word (n + 29)).toNat = n + 29 := X86.Counts.value (by omega)
    have wide : decide (n + 29 ≤ 28) = false := by simp
    rv_steps 4 code ex2 room [top, version, same, pass, obj, size, sign, value, wide, ptr,
      lengthWord fits] 48
    exact ⟨_, .refl, by dsimp only; decide, by simp [enterKept, put_apply], rfl, rfl, rfl,
      ⟨n + 29, by omega, by omega, rfl⟩, rfl⟩

/-- The local variables that describe the script and the two empty vectors. -/
def scriptCells (data : Word) : List (Word × Nat × Word) :=
  [(208#64, 8, data), (312#64, 8, 0), (320#64, 8, 0), (328#64, 8, 0), (336#64, 8, 0),
    (344#64, 8, 0), (352#64, 8, 0), (104#64, 8, 0), (112#64, 8, 0)]

/-- Their slots. -/
def scriptSlots : List (Word × Nat) := [(104#64, 16), (208#64, 8), (312#64, 24), (336#64, 24)]

variable {heap : Memory} {os : List (Word × Nat)} {j k : Nat} {w : Word}

/-- One more store to a listed slot. -/
private theorem slotStore (h : Changes ((err, 4) :: (exec, j) :: spots sp os) m heap) (o : Word)
    (fit : ∃ r ∈ os, (o - r.1).toNat + k ≤ r.2) :
    Changes ((err, 4) :: (exec, j) :: spots sp os) m (storeLE k heap (sp + o) w) := by
  obtain ⟨r, mem, fits⟩ := fit
  exact h.trans (.behind (.behind (StackBlock.spotStore mem fits heap w)))

/-- One more store to the execution data. -/
private theorem execStore (h : Changes ((err, 4) :: (exec, j) :: spots sp os) m heap) {o : Word}
    (fit : o.toNat + k ≤ j) :
    Changes ((err, 4) :: (exec, j) :: spots sp os) m (storeLE k heap (exec + o) w) :=
  h.trans (.store (List.mem_cons_of_mem _ List.mem_cons_self) fit (by simp) heap w)

/-- One more store to the status. -/
private theorem errStore (h : Changes ((err, 4) :: (exec, j) :: spots sp os) m heap) :
    Changes ((err, 4) :: (exec, j) :: spots sp os) m (storeLE 4 heap err w) :=
  h.trans (.store List.mem_cons_self (off := 0) (by decide) (by simp) heap w)

/-- The local variables are cleared. The status and two fields of the
execution data are written. -/
theorem enterStatus {size : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp)
    (errAt : r 19 = err) (some : err ≠ 0) (version : r 22 = v) (old : v = 0 ∨ v = 1)
    (length : r 15 = word size) (small : size ≤ 10029)
    (first : readLE m (sp + 48#64) 8 = data) (execAt : readLE m (sp + 80#64) 8 = exec)
    (flagsAt : readLE m (sp + 56#64) 8 = flags) (plain : flags &&& 64#64 = 0)
    (errWrite : DataAccess p.writable err 4) (execWrite : Span p.writable exec 40)
    (execEven : exec.toNat % 8 = 0)
    (errAway : DisjointRead err 4 (sp - BitVec.ofNat 64 65776) 67520)
    (execAway : DisjointRead exec 40 (sp - BitVec.ofNat 64 65776) 67520) :
    CheckedArrives p ⟨evalEntry + 284, r, m⟩ (fun t =>
      t.pc = evalEntry + 1122 ∧ (∀ j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 27], t.regs j = r j) ∧
      t.regs 15 = data ∧
      Changes ((err, 4) :: (exec, 40) :: spots sp scriptSlots) m t.mem ∧
      Cells t.mem sp (scriptCells data)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  have w36 := field_access execWrite execEven 36#64 4 (by decide) (by decide)
  have w33 := field_access execWrite execEven 33#64 1 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  have pass : decide (v.toNat ≤ 1) = true := by
    rcases old with rfl | rfl <;> decide
  have value : (word size).toNat = size := X86.Counts.value (by omega)
  have under : decide (10029 < size) = false := decide_eq_false (by omega)
  rw [show evalEntry + 284 = Piece.loop.base + 48 by decide]
  rv_steps 9 linked ex room [top, errAt, null, first]
  rv_steps 6 linked ex room [top, first, version, pass, length, value, under, execAt, flagsAt,
    plain, StackReads.beyondTop errAway, StackReads.beyond execAway] 886
  refine ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, ?_, ?_⟩
  · refine execStore (slotStore (slotStore (execStore (errStore ?_) (by decide)) _ (by decide)) _
      (by decide)) (by decide)
    refine slotStore (slotStore (slotStore (slotStore ?_ _ (by decide)) _ (by decide)) _
      (by decide)) _ (by decide)
    exact slotStore (slotStore (slotStore .refl _ (by decide)) _ (by decide)) _ (by decide)
  · simp only [Cells, scriptCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    rv_norm [StackReads.beyondTop errAway, StackReads.beyond execAway, and_self]

/-- The local variables are cleared. -/
private theorem enterCleared (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (first : readLE m (sp + 48#64) 8 = data) :
    CheckedArrives p ⟨evalEntry + 284, r, m⟩ (fun t =>
      t.pc = evalEntry + 302 ∧ (∀ i ∈ [2, 3, 4, 15, 19, 22], t.regs i = r i) ∧ t.regs 14 = 1 ∧
      Changes ((err, 4) :: (exec, j) :: spots sp scriptSlots) m t.mem ∧
      readLE t.mem (sp + 312#64) 8 = 0 ∧ readLE t.mem (sp + 328#64) 8 = 0) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 284 = Piece.loop.base + 48 by decide]
  rv_steps 8 linked ex room [top, first] 66
  refine ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, ?_,
    by rv_norm [and_self], by rv_norm [and_self]⟩
  refine slotStore (slotStore (slotStore (slotStore ?_ _ (by decide)) _ (by decide)) _
    (by decide)) _ (by decide)
  exact slotStore (slotStore (slotStore .refl _ (by decide)) _ (by decide)) _ (by decide)

/-- A script that is too long gets its status. The loop does not start. -/
theorem enterTooLong {size : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (errAt : r 19 = err) (some : err ≠ 0) (version : r 22 = v)
    (old : v = 0 ∨ v = 1) (length : r 15 = word size) (long : 10029 < size)
    (fits : size < 2 ^ 31) (first : readLE m (sp + 48#64) 8 = data)
    (errWrite : DataAccess p.writable err 4)
    (errAway : DisjointRead err 4 (sp - BitVec.ofNat 64 65776) 67520) :
    CheckedArrives p ⟨evalEntry + 284, r, m⟩ (fun t =>
      t.pc = evalEntry + 590 ∧ (∀ i ∈ [2, 3, 4], t.regs i = r i) ∧ t.regs 8 = 0 ∧
      Changes ((err, 4) :: (exec, j) :: spots sp scriptSlots) m t.mem ∧
      readLE t.mem (sp + 312#64) 8 = 0 ∧ readLE t.mem (sp + 328#64) 8 = 0 ∧
      readLE t.mem err 4 = 4) := by
  obtain ⟨t, path, pc, kept, one, keep, start, stop⟩ :=
    enterCleared (err := err) (exec := exec) (j := j) linked room top first
  replace linked := linked.trace path
  replace errAt := (kept 19 (by simp)).trans errAt
  replace version := (kept 22 (by simp)).trans version
  replace length := (kept 15 (by simp)).trans length
  obtain ⟨pcT, q, heap⟩ := t
  dsimp only at *
  subst pc
  refine (fun ⟨t, path', done⟩ => ⟨t, path.trans path', done⟩ :
    CheckedArrives p ⟨evalEntry + 302, q, heap⟩ _ → _) ?_
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  have null : (err == 0#64) = false := by simpa using some
  have pass : decide (v.toNat ≤ 1) = true := by
    rcases old with rfl | rfl <;> decide
  have value : (word size).toNat = size := X86.Counts.value (by omega)
  have over : decide (10029 < size) = true := decide_eq_true long
  rw [show evalEntry + 302 = Piece.loop.base + 66 by decide]
  rv_steps 5 linked ex room [errAt, one, null, version, pass, length, value, over] 850 1060
  rv_steps 1 linked ex room [] 354
  exact ⟨_, .refl, by dsimp only; decide,
    by simp [put_apply, kept 2 (by simp), kept 3 (by simp), kept 4 (by simp)], rfl,
    errStore (errStore keep),
    by rv_norm [StackReads.beyondTop errAway, start],
    by rv_norm [StackReads.beyondTop errAway, stop],
    by rw [X86.StackReads.four]; decide⟩

end BtcLean.Impl.ISA.RV64.CoreEval
