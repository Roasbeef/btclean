import BtcLean.Impl.ISA.X86.EvalLegacyModeSkip
import BtcLean.Impl.ISA.X86.LegacyHashCopy
import BtcLean.Impl.ISA.X86.LegacyHashSlots

/-!
  # The fields of one input in x86-64 SignatureHash

  Each input takes the outpoint hash, the output number, a script and a
  sequence. The script is empty for every input other than the signed
  one. These are the blocks between the calls to the hash services.

  Checked claims:
  * Every block reaches its service with the documented source.
  * NONE and SINGLE write sequence zero for the other inputs.
  * The loop ends after the stored number of inputs.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open WitnessHash
open LegacyHash (modeWord payMask baseType clearSequence clearSequence_eq)
open CoreSha (Service)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script tx vec row dst off back : Word} {m : Memory}
  {rs : List (Word × Nat)} {t : State} {i j n : Nat} {method : UInt8}

/-- The live registers in the input loop. -/
structure Live (sp script tx : Word) (j : Nat) (g : Nat → Word) : Prop where
  /-- The script object. -/
  script : g 3 = script
  /-- The hash context. -/
  hash : g 13 = sp + mainAt
  /-- The position of the input. -/
  index : g 14 = word j
  /-- The transaction. -/
  tx : g 15 = tx

/-- The scaled position of an input record. -/
theorem scale104 (w : Word) :
    ((w + (w + w <<< 1) <<< 2) <<< 3) = 104#64 * w := by bv_decide

/-- The signed input is written alone under ANYONECANPAY. -/
theorem aloneSite (h : Point sp fs m rs t.regs 324#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (one : payMask method = 128) (header : UserSpan p.readable tx 8) :
    CheckedArrives p t (fun u => Call .write sp fs u.regs t.mem (sp + mainAt) 364#64 u ∧
      Live sp script tx j u.regs ∧
      (u.regs 5 = readLE t.mem tx 8 + word (104 * i) ∧ u.regs 12 = word (104 * i)) ∧
      u.regs 6 = readLE t.mem tx 8 + word (104 * i) ∧ u.regs 2 = 32#64) := by
  have pay := loc.pay.trans one
  have dist := loc.row
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 128#64))) == 0#64) = false := by decide
  replace pay : readLE mem (sp + 64#64) 4 = 128#64 := pay
  x86_walk linked ex room [top, r15, r13, pay, dist, test, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    fun _ _ => rfl⟩, ⟨r3, r13, r14, r15⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Without ANYONECANPAY the loop starts with the first input. -/
theorem loopSite (h : Point sp fs m rs t.regs 324#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (all : payMask method = 0) (header : UserSpan p.readable tx 8) :
    CheckedArrives p t (fun u => Point sp fs m rs u.regs 640#64 u ∧ u.mem = t.mem ∧
      Live sp script tx j u.regs ∧ u.regs 0 = readLE t.mem tx 8) := by
  have pay := loc.pay.trans all
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 0#64))) == 0#64) = true := by decide
  replace pay : readLE mem (sp + 64#64) 4 = 0#64 := pay
  x86_steps 1 linked ex room [top, r15, pay, test, ↓reduceIte] 640
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
    ⟨r3, r13, r14, r15⟩, rfl⟩

/-- The outpoint hash of the input at the loop position. -/
theorem hashSite (h : Point sp fs m rs t.regs 640#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (rows : t.regs 0 = vec) :
    CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 8 t.mem (sp + 16#64) (word (104 * j))) (sp + mainAt)
        681#64 u ∧
      Live sp script tx j u.regs ∧ u.regs 5 = vec + word (104 * j) ∧
      u.regs 6 = vec + word (104 * j) ∧ u.regs 2 = 32#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have scale := scale104 (word j)
  have eq : 104#64 * word j = word (104 * j) := (BitVec.ofNat_mul ..).symm
  x86_walk linked ex room [top, r13, r14, rows, scale, eq]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    fun _ _ => rfl⟩, ⟨r3, r13, r14, r15⟩, rfl, rfl, rfl⟩

/-- The output number is copied to a local and written. Both arms of the
loop use the same local. -/
theorem numberSite (h : Point sp fs m rs t.regs off t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (arm : off = 364#64 ∧ back = 392#64 ∨ off = 681#64 ∧ back = 709#64) (at_ : t.regs 5 = row)
    (read : UserSpan p.readable (row + 32#64) 4) :
    CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 4 t.mem (sp + 152#64)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE t.mem (row + 32#64) 4)))) (sp + mainAt)
        back u ∧
      Live sp script tx j u.regs ∧ u.regs 12 = t.regs 12 ∧
      u.regs 6 = sp + 152#64 ∧ u.regs 2 = 4#64) := by
  have ptr := loc.ptr
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  rcases arm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    x86_walk linked ex room [top, r13, at_, ptr]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    fun _ _ => rfl⟩, ⟨r3, r13, r14, r15⟩, rfl, rfl, rfl⟩

/-- The single input continues with the script code. -/
theorem aloneScript (h : Point sp fs m rs t.regs 392#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) :
    CheckedArrives p t (fun u => u.pc = here + 397#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      u.mem = storeLE 8 t.mem (sp + 16#64) (t.regs 12) ∧ Live sp script tx j u.regs) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  x86_steps 1 linked ex room [top] 397
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, ⟨r3, r13, r14, r15⟩⟩

/-- Only the signed position continues with the script code. -/
theorem choiceSite (h : Point sp fs m rs t.regs 709#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (fit : i < 2 ^ 32) (lt : j < 2 ^ 32) :
    CheckedArrives p t (fun u =>
      Point sp fs m rs u.regs (if j = i then 397#64 else 720#64) u ∧ u.mem = t.mem ∧
      Live sp script tx j u.regs) := by
  have index := loc.index
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have lowi := Counts.low fit
  have lowj := Counts.low lt
  have test := Counts.same (n := i) (k := j) (by omega) (by omega)
  by_cases eq : j = i
  · replace test := test.trans (decide_eq_true eq.symm)
    rw [ite_eq_left eq]
    x86_steps 1 linked ex room [top, r14, index, lowi, lowj, test, ↓reduceIte] 397
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
      ⟨r3, r13, r14, r15⟩⟩
  · replace test := test.trans (decide_eq_false (Ne.symm eq))
    rw [ite_eq_right eq]
    x86_steps 1 linked ex room [top, r14, index, lowi, lowj, test, Bool.false_eq_true,
      ↓reduceIte] 720
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
      ⟨r3, r13, r14, r15⟩⟩

/-- The cleared local script of an input that is not signed. -/
def emptied (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 512#64) 0#64) (sp + 520#64) 0#64)
    (sp + 528#64) 0#64) (sp + 536#64) 0#64

/-- Another input writes the length zero. -/
theorem emptySite (h : Point sp fs m rs t.regs 720#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) :
    CheckedArrives p t (fun u =>
      Call .count sp fs u.regs (emptied t.mem sp) (sp + mainAt) 750#64 u ∧
      Live sp script tx j u.regs ∧ u.regs 6 = 0) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  x86_walk linked ex room [top, r13]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq, emptied],
    by rw [link_eq]; rfl, rfl, fun _ _ => rfl⟩, ⟨r3, r13, r14, r15⟩, rfl⟩

/-- The cleared local script is inline. -/
theorem empty_small : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
    (BitVec.truncate 32 0#64)))).toNat < (BitVec.zeroExtend 64
      (BitVec.truncate 32 28#64)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 28#64)) = true := by decide

/-- The cleared local script has length zero. -/
theorem empty_zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
    (BitVec.truncate 32 0#64))) == 0#64) = true := by decide

/-- The unsigned test of the stored mode against one. -/
theorem mode_small (method : UInt8) :
    (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (modeWord method))).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 (modeWord method)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = clearSequence method := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 by decide]
  exact clearSequence_eq method

/-- NONE and SINGLE write sequence zero for this input. -/
theorem zeroSite (h : Point sp fs m rs t.regs 750#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (len : readLE t.mem (sp + 540#64) 4 = 0) (clear : clearSequence method = true) :
    CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 4 t.mem (sp + 148#64) 0#64) (sp + mainAt) 830#64 u ∧
      Live sp script tx j u.regs ∧ True ∧ u.regs 6 = sp + 148#64 ∧ u.regs 2 = 4#64) := by
  have mode := loc.mode
  have test := (mode_small method).trans clear
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  x86_walk linked ex room [top, r13, len, mode, test, empty_small, empty_zero, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    fun _ _ => rfl⟩, ⟨r3, r13, r14, r15⟩, rfl, rfl⟩

/-- The other modes keep the sequence of this input. -/
theorem keepSite (h : Point sp fs m rs t.regs 750#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (len : readLE t.mem (sp + 540#64) 4 = 0) (clear : clearSequence method = false) :
    CheckedArrives p t (fun u => Point sp fs m rs u.regs 903#64 u ∧ u.mem = t.mem ∧
      Live sp script tx j u.regs) := by
  have mode := loc.mode
  have test := (mode_small method).trans clear
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  x86_steps 3 linked ex room [top, r13, len, mode, test, empty_small, empty_zero, Bool.not_false,
    ↓reduceIte] 903
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
    ⟨r3, r13, r14, r15⟩⟩

/-- The sequence is copied to a local and written. -/
theorem sequenceSite (h : Point sp fs m rs t.regs 903#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (dist : readLE t.mem (sp + 16#64) 8 = off)
    (rows : readLE t.mem tx 8 + off = row) (header : UserSpan p.readable tx 8)
    (read : UserSpan p.readable (row + 72#64) 4) :
    CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 4 t.mem (sp + 144#64)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE t.mem (row + 72#64) 4)))) (sp + mainAt)
        947#64 u ∧
      Live sp script tx (j + 1) u.regs ∧ True ∧ u.regs 6 = sp + 144#64 ∧ u.regs 2 = 4#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have place : readLE mem tx 8 + (off + 72#64) = row + 72#64 := by
    rw [← BitVec.add_assoc, rows]
  have step : word j + 1#64 = word (j + 1) := Counts.add j 1
  x86_walk linked ex room [top, r13, r14, r15, dist, place, step]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    fun _ _ => rfl⟩, ⟨r3, r13, rfl, r15⟩, rfl, rfl⟩

/-- After a kept sequence the loop goes on or ends. -/
theorem againSite (h : Point sp fs m rs t.regs 947#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (fit : n < 2 ^ 32) (lt : j < 2 ^ 32) :
    CheckedArrives p t (fun u =>
      Point sp fs m rs u.regs (if j < n then 324#64 else 960#64) u ∧ u.mem = t.mem ∧
      Live sp script tx j u.regs) := by
  have count := loc.count
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have lown := Counts.low fit
  have lowj := Counts.low lt
  have valn := Counts.value (n := n) (by omega)
  have valj := Counts.value (n := j) (by omega)
  by_cases more : j < n
  · rw [ite_eq_left more]
    x86_steps 1 linked ex room [top, r14, count, lown, lowj, valn, valj, more, decide_true,
      ↓reduceIte] 324
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
      ⟨r3, r13, r14, r15⟩⟩
  · rw [ite_eq_right more]
    x86_steps 1 linked ex room [top, r14, count, lown, lowj, valn, valj, more, decide_false,
      Bool.false_eq_true, ↓reduceIte] 960
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
      ⟨r3, r13, r14, r15⟩⟩

/-- After a cleared sequence the loop goes on or ends. -/
theorem zeroNext (h : Point sp fs m rs t.regs 830#64 t) (env : Env p sp t.mem)
    (live : Live sp script tx j t.regs) (loc : Locals t.mem sp dst i n method)
    (fit : n < 2 ^ 32) (lt : j + 1 < 2 ^ 32) (header : UserSpan p.readable tx 8) :
    CheckedArrives p t (fun u =>
      Point sp fs m rs u.regs (if j + 1 < n then 640#64 else 960#64) u ∧ u.mem = t.mem ∧
      Live sp script tx (j + 1) u.regs ∧ (j + 1 < n → u.regs 0 = readLE t.mem tx 8)) := by
  have count := loc.count
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨r3, r13, r14, r15⟩ := live
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have lown := Counts.low fit
  have lowj := Counts.low lt
  have valn := Counts.value (n := n) (by omega)
  have valj := Counts.value (n := j + 1) (by omega)
  have step : word j + 1#64 = word (j + 1) := Counts.add j 1
  by_cases more : j + 1 < n
  · rw [ite_eq_left more]
    x86_steps 2 linked ex room [top, r14, r15, step, count, lown, lowj, valn, valj, more,
      decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 640
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
    ⟨r3, r13, rfl, r15⟩, fun _ => rfl⟩
  · rw [ite_eq_right more]
    x86_steps 1 linked ex room [top, r14, r15, step, count, lown, lowj, valn, valj, more,
      decide_false, Bool.not_false, ↓reduceIte] 960
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, fun _ _ => rfl, rfl, df, change⟩, rfl,
    ⟨r3, r13, rfl, r15⟩, fun no => no.elim⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
