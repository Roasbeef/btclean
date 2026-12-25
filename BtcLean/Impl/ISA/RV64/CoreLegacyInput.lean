import BtcLean.Impl.ISA.RV64.CoreLegacyScan
import BtcLean.Impl.ISA.RV64.WitnessHashFields
import BtcLean.Script.Sighash.Common

/-!
  # One input in RV64 legacy signature hashing

  The loop writes the outpoint, the script and the sequence of an input.
  Under ANYONECANPAY it writes only the signed input.

  Checked claims:
  * Each block passes the bytes of the right record to Write.
  * Only the signed position continues with the script code.
  * NONE and SINGLE write sequence zero for the other inputs.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (isNone isSingle anyoneCanPay)
open CoreSha (Service saved)
open Eval.WitnessHash
open CoreSpend (Room field_access first_access)
open X86 (Counts.value Counts.signed Counts.add Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {sp script tx gp tp vec row dist : Word} {m : Memory}
  {r : Nat → Word} {i j n : Nat} {method : UInt8}

/-- The hash type as an argument. -/
def fullWord (method : UInt8) : Word := method.toBitVec.zeroExtend 64

/-- The base type less two. -/
def modeWord (method : UInt8) : Word := signed ((fullWord method &&& 31#64) +
  18446744073709551614#64)

/-- The other inputs get sequence zero. -/
def clears (method : UInt8) : Bool := isNone method.toUInt32 || isSingle method.toUInt32

/-- The unsigned test of the stored mode against one. -/
theorem mode_test (method : UInt8) :
    decide ((modeWord method).toNat ≤ 1) = clears method := by
  have all : ∀ i : Fin 256, decide ((modeWord ⟨⟨i⟩⟩).toNat ≤ 1) = clears ⟨⟨i⟩⟩ := by
    decide +kernel
  exact all method.toBitVec.toFin

/-- The ANYONECANPAY bit. -/
theorem pay_test (method : UInt8) :
    (fullWord method &&& 128#64 == 0#64) = !anyoneCanPay method.toUInt32 := by
  have all : ∀ i : Fin 256, (fullWord ⟨⟨i⟩⟩ &&& 128#64 == 0#64) =
      !anyoneCanPay (⟨⟨i⟩⟩ : UInt8).toUInt32 := by decide +kernel
  exact all method.toBitVec.toFin

/-- The values of the fixed locals during both loops. -/
structure Locals (m : Memory) (sp : Word) (i n : Nat) (method : UInt8) : Prop where
  /-- The base type. -/
  kind : readLE m (sp + 8#64) 8 = fullWord method &&& 31#64
  /-- The ANYONECANPAY bit. -/
  pay : readLE m (sp + 16#64) 8 = fullWord method &&& 128#64
  /-- The number of inputs that are written. -/
  count : readLE m (sp + 24#64) 8 = word n
  /-- The address of the local for the output number. -/
  number : readLE m (sp + 32#64) 8 = sp + 152#64
  /-- The base type less two. -/
  mode : readLE m (sp + 40#64) 8 = modeWord method
  /-- The address of the local for the sequence. -/
  sequence : readLE m (sp + 64#64) 8 = sp + 144#64
  /-- The distance of the signed input record. -/
  row : readLE m (sp + 72#64) 8 = word (104 * i)

/-- The ranges that the input and output loops may change. -/
def hot : List (Word × Nat) := [below, (0#64, 8), (128#64, 48), (504#64, 40), (mainAt, 104)]

/-- The fixed locals survive every write of the loops. -/
theorem Locals.after {heap : Memory} (h : Locals m sp i n method)
    (keep : Changes (spots sp hot) m heap) : Locals heap sp i n method :=
  ⟨(keep.read (clearSpot sp _ _ (by decide))).trans h.kind,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.pay,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.count,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.number,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.mode,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.sequence,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.row⟩

/-- The signed input is written alone under ANYONECANPAY. -/
theorem aloneSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (one : anyoneCanPay method.toUInt32 = true)
    (header : DataAccess p.readable tx 8) :
    CheckedArrives p ⟨here + 312, r, m⟩ (fun t => Call .write sp t.regs m (sp + mainAt) 340#64 t ∧
      Live sp script tx gp tp i j t.regs ∧
      (t.regs 23 = readLE m tx 8 + word (104 * i) ∧ t.regs 25 = word (104 * i)) ∧
      t.regs 11 = readLE m tx 8 + word (104 * i) ∧ t.regs 12 = 32#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  have test : (fullWord method &&& 128#64 == 0#64) = false := (pay_test method).trans (by simp
    [one])
  rv_steps 2 linked ex room [top, r20, r21, loc.pay, loc.row, test]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩, live.same (by simp [steady,
    put_apply]),
    ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Without ANYONECANPAY the outpoint hash of the input at the loop
position is written. -/
theorem hashSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (all : anyoneCanPay method.toUInt32 = false)
    (header : DataAccess p.readable tx 8) :
    CheckedArrives p ⟨here + 312, r, m⟩ (fun t => Call .write sp t.regs m (sp + mainAt) 572#64 t ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 23 = readLE m tx 8 + word (104 * j) ∧
      t.regs 11 = readLE m tx 8 + word (104 * j) ∧ t.regs 12 = 32#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  have r24 := live.dist
  have test : (fullWord method &&& 128#64 == 0#64) = true := (pay_test method).trans (by simp [all])
  rv_steps 2 linked ex room [top, r20, r21, r24, loc.pay, test]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩, live.same (by simp [steady,
    put_apply]),
    rfl, rfl, rfl⟩

/-- The output number of the single input is copied to a local and
written. The distance of the record is stored too. -/
theorem aloneNumber (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (at_ : r 23 = row) (off : r 25 = dist)
    (read : DataAccess p.readable (row + 32#64) 4) :
    CheckedArrives p ⟨here + 340, r, m⟩ (fun t => Call .write sp t.regs
        (storeLE 8 (storeLE 4 m (sp + 152#64) (signed (readLE m (row + 32#64) 4))) sp dist)
        (sp + mainAt) 358#64 t ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 11 = sp + 152#64 ∧
      t.regs 12 = 4#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have ptr := loc.number
  rv_steps 3 linked ex room [top, r20, at_, off, ptr]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩, live.same (by simp [steady,
    put_apply]),
    rfl, rfl⟩

/-- The output number of any other input. -/
theorem numberSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (at_ : r 23 = row)
    (read : DataAccess p.readable (row + 32#64) 4) :
    CheckedArrives p ⟨here + 572, r, m⟩ (fun t => Call .write sp t.regs
        (storeLE 4 m (sp + 152#64) (signed (readLE m (row + 32#64) 4))) (sp + mainAt) 588#64 t ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 11 = sp + 152#64 ∧
      t.regs 12 = 4#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have ptr := loc.number
  rv_steps 2 linked ex room [top, r20, at_, ptr]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩, live.same (by simp [steady,
    put_apply]),
    rfl, rfl⟩

/-- The signed position stores its distance and continues with the script
code. -/
theorem choiceSigned (env : Env p sp m) (live : Live sp script tx gp tp i j r) (mine : j = i) :
    CheckedArrives p ⟨here + 588, r, m⟩ (fun t => t.pc = here + 358 ∧
      t.mem = storeLE 8 m sp (word (104 * j)) ∧ Live sp script tx gp tp i j t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r22 := live.index
  have r24 := live.dist
  have r27 := live.signed
  subst mine
  rv_steps 3 linked ex room [top, r22, r24, r27, beq_self_eq_true] 358
  exact ⟨_, .refl, rfl, rfl, live⟩

/-- The cleared local script of an input that is not signed. -/
def emptied (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 504#64) 0#64) (sp + 512#64) 0#64)
    (sp + 520#64) 0#64) (sp + 528#64) 0#64

/-- Another input writes the length zero. -/
theorem choiceOther (env : Env p sp m) (live : Live sp script tx gp tp i j r) (other : j ≠ i)
    (one : i < 2 ^ 32) (two : j < 2 ^ 32) :
    CheckedArrives p ⟨here + 588, r, m⟩ (fun t =>
      Call .count sp t.regs (emptied m sp) (sp + mainAt) 618#64 t ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 11 = 0) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r22 := live.index
  have r27 := live.signed
  have test := (Counts.same (n := i) (k := j) (by omega) (by omega)).trans
    (decide_eq_false (Ne.symm other))
  rv_steps 6 linked ex room [top, r20, r22, r27, test]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [steady, put_apply]), rfl⟩

/-- NONE and SINGLE write sequence zero for this input. -/
theorem zeroSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (len : readLE m (sp + 532#64) 4 = 0)
    (clear : clears method = true) :
    CheckedArrives p ⟨here + 618, r, m⟩ (fun t =>
      Call .write sp t.regs (storeLE 4 m (sp + 148#64) 0#64) (sp + mainAt) 882#64 t ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 11 = sp + 148#64 ∧
      t.regs 12 = 4#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have mode := loc.mode
  have test := of_decide_eq_true ((mode_test method).trans clear)
  have none : BitVec.signExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  have zero : (0#64 == 0#64) = true := by decide
  rv_steps 5 linked ex room [top, r20, mode, len, none, zero, test, Nat.not_lt.mpr test,
    (by decide : (0 : Nat) ≤ 28), (by decide : ¬ (28 : Nat) < 0)] 646
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [steady, put_apply]), rfl, rfl⟩

/-- The other modes keep the sequence of this input. -/
theorem keepSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (len : readLE m (sp + 532#64) 4 = 0)
    (clear : clears method = false) :
    CheckedArrives p ⟨here + 618, r, m⟩ (fun t => t.pc = here + 656 ∧
      t.mem = storeLE 8 m sp (word (104 * j)) ∧ Live sp script tx gp tp i j t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r24 := live.dist
  have mode := loc.mode
  have test := of_decide_eq_false ((mode_test method).trans clear)
  have none : BitVec.signExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  have zero : (0#64 == 0#64) = true := by decide
  rv_steps 4 linked ex room [top, r24, mode, len, none, zero, test, Nat.lt_of_not_le test,
    (by decide : (0 : Nat) ≤ 28), (by decide : ¬ (28 : Nat) < 0)] 646 656
  exact ⟨_, .refl, rfl, rfl, live.same (by simp [steady, put_apply])⟩

/-- The sequence is copied to a local and written. -/
theorem sequenceSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (off : readLE m sp 8 = dist)
    (rows : readLE m tx 8 + dist = row) (header : DataAccess p.readable tx 8)
    (read : DataAccess p.readable (row + 72#64) 4) :
    CheckedArrives p ⟨here + 656, r, m⟩ (fun t => Call .write sp t.regs
        (storeLE 4 m (sp + 144#64) (signed (readLE m (row + 72#64) 4))) (sp + mainAt) 678#64 t ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 11 = sp + 144#64 ∧
      t.regs 12 = 4#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  have ptr := loc.sequence
  have place : readLE m tx 8 + (dist + 72#64) = row + 72#64 := by rw [← BitVec.add_assoc, rows]
  rv_steps 2 linked ex room [top, r20, r21, off, ptr, place]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [steady, put_apply]), rfl, rfl⟩

/-- A cleared sequence joins the end of the loop. -/
theorem zeroNext (env : Env p sp m) (live : Live sp script tx gp tp i j r) :
    CheckedArrives p ⟨here + 882, r, m⟩ (fun t => t.pc = here + 678 ∧ t.mem = m ∧
      Live sp script tx gp tp i j t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  rv_steps 1 linked ex linked [] 678
  exact ⟨_, .refl, rfl, rfl, live⟩

/-- The loop goes on or ends. -/
theorem againSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (loc : Locals m sp i n method) (fit : n < 2 ^ 30) (lt : j < 2 ^ 30) :
    CheckedArrives p ⟨here + 678, r, m⟩ (fun t =>
      t.pc = here + (if j + 1 < n then 312 else 690) ∧ t.mem = m ∧
      Live sp script tx gp tp i (j + 1) t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have count := loc.count
  have r22 := live.index
  have r24 := live.dist
  have valn := Counts.value (n := n) (by omega)
  have valj := Counts.value (n := j + 1) (by omega)
  have step : word j + 1#64 = word (j + 1) := Counts.add j 1
  have sign := Counts.signed (n := j + 1) (by omega)
  have move : word (104 * j) + 104#64 = word (104 * (j + 1)) := Counts.add (104 * j) 104
  have live' : ∀ q : Nat → Word, (∀ k ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 27], q k = r k) →
      q 22 = word (j + 1) → q 24 = word (104 * (j + 1)) →
      Live sp script tx gp tp i (j + 1) q := fun q eq one two =>
    ⟨(eq 2 (by simp)).trans live.top, (eq 3 (by simp)).trans live.gp,
      (eq 4 (by simp)).trans live.tp, (eq 8 (by simp)).trans live.script,
      (eq 9 (by simp)).trans live.name, (eq 18 (by simp)).trans live.iter,
      (eq 19 (by simp)).trans live.mark, (eq 20 (by simp)).trans live.hash,
      (eq 21 (by simp)).trans live.tx, one, two, (eq 27 (by simp)).trans live.signed⟩
  by_cases more : j + 1 < n
  · rw [ite_eq_left more]
    rv_steps 1 linked ex room [top, count, r22, r24, valn, valj, step, sign, move, more] 312
    exact ⟨_, .refl, rfl, rfl, live' _ (by simp [put_apply]) rfl rfl⟩
  · rw [ite_eq_right more]
    rv_steps 1 linked ex room [top, count, r22, r24, valn, valj, step, sign, move, more] 312
    exact ⟨_, .refl, rfl, rfl, live' _ (by simp [put_apply]) rfl rfl⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
