import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreScriptHashObject
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The test for a pay-to-script-hash script on RV64

  The function IsPayToScriptHash looks at the length and at three fixed
  bytes of the script.

  Checked claims:
  * The result is the value of the reference function.
  * The function changes only its own frame and keeps the registers of its
    caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked)
open CoreSha (saved)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp cell guard back script data : Word} {r : Nat → Word}
  {code : List UInt8}

/-- The entry of the function. -/
abbrev hashEntry : Word := coreRV64IsPayToScriptHashBase

/-- The table entry of the stack guard, relative to the function. -/
theorem hashGuard : hashEntry + 7017986#64 = guardSlot := by decide

/-- The registers that the body does not change. -/
def Quiet (r : Nat → Word) (t : State) : Prop := ∀ j ∈ 2 :: 15 :: saved, t.regs j = r j

/-- Show that a step keeps these registers. -/
local macro "quiet" : tactic => `(tactic| simp [Quiet, saved, put_apply])

/-- The prologue and the length of the script. -/
theorem hashEnter (linked : Linked p m) (room : Room p 0 32 0 sp) (top : r 2 = sp + 32#64)
    (link : r 1 = back) (obj : r 10 = script)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 0) (0 + 32) cell guard)
    (own : ScriptAt p m script data code) (apart : Apart (sp, 32) (script, 32)) :
    CheckedArrives p ⟨hashEntry, r, m⟩ fun t =>
      ((code.length = 23 ∧ ((t.pc = hashEntry + 98 ∧ data = script) ∨
        (t.pc = hashEntry + 58 ∧ readLE m script 8 = data))) ∨
        (code.length ≠ 23 ∧ t.pc = hashEntry + 32)) ∧
      t.regs 2 = sp ∧ t.regs 10 = script ∧ t.regs 15 = cell ∧ (∀ j ∈ saved, t.regs j = r j) ∧
      Changes (spots sp [(0#64, 32)]) m t.mem ∧
      Cells t.mem sp [(8#64, 8, guard), (24#64, 8, back)] := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have s1 := seen.slotRead
  have s2 := seen.read
  have a28 := field_access own.objectRead own.even 28#64 4 (by decide) (by decide)
  have g28 : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 32) (script + 28#64) 4 := by
    rw [BitVec.sub_zero]
    exact (apart.mono_right (.at_ (s := (script, 32)) 28#64 4 (by simp))).reads
  have small := own.small
  have cells (a b : Word) : Cells (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m (sp + 8#64) a)
      (sp + 24#64) b) sp [(8#64, 8, a), (24#64, 8, b)] := by
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    rv_norm [and_self]
  rcases own.object with ⟨size, inline, rfl⟩ | ⟨size, ptr⟩
  · replace size : readLE m (script + 28#64) 4 = word code.length := size
    rv_steps 2 linked ex room [top, link, obj, hashGuard, seen.slot, seen.value, size,
      X86.Counts.signed (n := code.length) (by omega)]
    rv_steps 1 linked ex room [X86.Counts.value (show code.length < 2 ^ 64 by omega),
      decide_eq_false (show ¬28 < code.length by omega), Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [show (word code.length == 23#64) = decide (code.length = 23) from
      X86.Counts.same (by omega) (by decide)]
    by_cases fits : code.length = 23
    · simp only [fits, decide_true, ↓reduceIte]
      exact ⟨_, .refl, .inl ⟨trivial, .inl ⟨rfl, trivial⟩⟩, rfl, obj, rfl,
        by simp [saved, put_apply], by rv_spots, cells _ _⟩
    · simp only [show (decide (code.length = 23)) = false from decide_eq_false fits,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, .inr ⟨fits, rfl⟩, rfl, obj, rfl,
        by simp [saved, put_apply], by rv_spots, cells _ _⟩
  · replace size : readLE m (script + 28#64) 4 = word (code.length + 29) := size
    rv_steps 2 linked ex room [top, link, obj, hashGuard, seen.slot, seen.value, size,
      X86.Counts.signed (n := code.length + 29) (by omega)]
    rv_steps 1 linked ex room [X86.Counts.value (show code.length + 29 < 2 ^ 64 by omega),
      decide_eq_true (show 28 < code.length + 29 by omega), ↓reduceIte]
    rv_steps 1 linked ex room [bne, show (word (code.length + 29) == 52#64) =
      decide (code.length + 29 = 52) from X86.Counts.same (by omega) (by decide)]
    by_cases fits : code.length = 23
    · simp only [fits, Nat.reduceAdd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, .inl ⟨trivial, .inr ⟨rfl, ptr⟩⟩, rfl, obj, rfl,
        by simp [saved, put_apply], by rv_spots, cells _ _⟩
    · simp only [show ¬code.length + 29 = 52 by omega, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, .inr ⟨fits, rfl⟩, rfl, obj, rfl,
        by simp [saved, put_apply], by rv_spots, cells _ _⟩

/-- The comparison of a byte with the first fixed byte. -/
private theorem isHash (a : BitVec 8) :
    (BitVec.zeroExtend 64 a == 169#64) = decide (a = 169#8) := by bv_decide

/-- The comparison of a byte with the second fixed byte. -/
private theorem isPush (a : BitVec 8) :
    (BitVec.zeroExtend 64 a == 20#64) = decide (a = 20#8) := by bv_decide

/-- The comparison of a byte with the last fixed byte. -/
private theorem isEqual (c : BitVec 8) :
    ((BitVec.zeroExtend 64 c + 18446744073709551481#64).toNat < 1) = (c = 135#8) := by
  revert c
  decide +kernel

/-- The first byte. -/
theorem hashFirst (linked : Linked p m) (own : ScriptAt p m script data code)
    (len : code.length = 23) {a : BitVec 8} (first : readLE m data 1 = a.zeroExtend 64)
    (obj : r 10 = script) {pc : Word} (form : (pc = hashEntry + 98 ∧ data = script) ∨
      (pc = hashEntry + 58 ∧ readLE m script 8 = data)) :
    CheckedArrives p ⟨pc, r, m⟩ fun t =>
      t.pc = hashEntry + (if a = 169#8 then 72 else 32) ∧ Quiet r t ∧
      (a = 169#8 → t.regs 10 = data) ∧ t.mem = m := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have r0 : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, span_head own.read (by omega)⟩
  rcases form with ⟨rfl, rfl⟩ | ⟨rfl, ptr⟩
  · rv_steps 1 linked ex linked [obj, first, bne, isHash]
    by_cases one : a = 169#8
    · simp only [one, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 linked ex linked []
      exact ⟨_, .refl, rfl, by quiet, fun _ => obj, rfl⟩
    · simp only [one, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, rfl, by quiet, fun no => no.elim, rfl⟩
  · have r8 := first_access own.objectRead own.even 8 (by decide) (by decide)
    rv_steps 1 linked ex linked [obj, ptr, first, bne, isHash]
    by_cases one : a = 169#8
    · simp only [one, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, rfl, by quiet, fun _ => rfl, rfl⟩
    · simp only [one, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, rfl, by quiet, fun no => no.elim, rfl⟩

/-- The other two bytes. -/
theorem hashRest (linked : Linked p m) (read : Span p.readable data 23) (obj : r 10 = data)
    {b c : BitVec 8} (second : readLE m (data + 1#64) 1 = b.zeroExtend 64)
    (last : readLE m (data + 22#64) 1 = c.zeroExtend 64) :
    CheckedArrives p ⟨hashEntry + 72, r, m⟩ fun t =>
      t.pc = hashEntry + (if b = 20#8 then 34 else 32) ∧ Quiet r t ∧
      (b = 20#8 → t.regs 10 = if c = 135#8 then 1 else 0) ∧ t.mem = m := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have r1 : DataAccess p.readable (data + 1#64) 1 := ⟨Nat.mod_one _, read.field 1 1 (by decide)⟩
  have r22 : DataAccess p.readable (data + 22#64) 1 :=
    ⟨Nat.mod_one _, read.field 22 1 (by decide)⟩
  rv_steps 1 linked ex linked [obj, second, bne, isPush]
  by_cases two : b = 20#8
  · simp only [two, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [obj, last, isEqual]
    refine ⟨_, .refl, rfl, by quiet, fun _ => ?_, rfl⟩
    by_cases three : c = 135#8 <;> simp [three, put_apply]
  · simp only [two, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨_, .refl, rfl, by quiet, fun no => no.elim, rfl⟩

/-- A test has failed. -/
theorem hashNone (linked : Linked p m) :
    CheckedArrives p ⟨hashEntry + 32, r, m⟩ fun t =>
      t.pc = hashEntry + 34 ∧ Quiet r t ∧ t.regs 10 = 0 ∧ t.mem = m := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  rv_steps 1 linked ex linked [] 34
  exact ⟨_, .refl, rfl, by quiet, rfl, rfl⟩

/-- The epilogue. -/
theorem hashLeave (linked : Linked p m) (room : Room p 0 32 0 sp) (top : r 2 = sp)
    (at_ : r 15 = cell) (seen : GuardSeen p m (sp - BitVec.ofNat 64 0) (0 + 32) cell guard)
    (cells : Cells m sp [(8#64, 8, guard), (24#64, 8, back)]) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨hashEntry + 34, r, m⟩ fun t => t.pc = back ∧ t.regs 2 = sp + 32#64 ∧
      (∀ j ∈ saved, t.regs j = r j) ∧ t.regs 10 = r 10 ∧ t.mem = m := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨canary, link⟩ := cells
  have s2 := seen.read
  rv_steps 1 linked ex room [top, at_, canary, seen.value, bne, BitVec.xor_self,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [top, link]
  exact ⟨_, .refl, even_link even, rfl, by simp [saved, put_apply], rfl, rfl⟩

/-- The reference looks at the same three bytes. -/
private theorem hashBytes_eq (len : code.length = 23) :
    Script.isPayToScriptHash code = true ↔ code[0].toBitVec = 169#8 ∧ code[1].toBitVec = 20#8 ∧
      code[22].toBitVec = 135#8 := by
  have test (x : UInt8) (y : UInt8) : (x.toBitVec = y.toBitVec) = (x = y) := by
    rw [UInt8.toBitVec_inj]
  simp only [Script.isPayToScriptHash, len,
    List.getElem?_eq_getElem (show 0 < code.length by omega),
    List.getElem?_eq_getElem (show 1 < code.length by omega),
    List.getElem?_eq_getElem (show 22 < code.length by omega), Bool.and_eq_true, beq_iff_eq,
    Option.some.injEq, true_and, and_assoc]
  rw [← test, ← test, ← test]
  rfl

/-- The result is the value of the reference function. -/
theorem hashTest (linked : Linked p m) (room : Room p 0 32 0 sp) (top : r 2 = sp + 32#64)
    (link : r 1 = back) (even : back.toNat % 2 = 0) (obj : r 10 = script)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 0) (0 + 32) cell guard)
    (own : ScriptAt p m script data code) (apart : Apart (sp, 32) (script, 32))
    (clear : Apart (sp, 32) (data, code.length)) :
    CheckedArrives p ⟨hashEntry, r, m⟩ fun t => CallSite (sp + 32#64) r back t ∧
      t.regs 10 = (if Script.isPayToScriptHash code then 1 else 0) ∧
      Changes [(sp, 32)] m t.mem := by
  obtain ⟨u, path, form, top1, obj1, at1, kept1, keep, cells⟩ :=
    hashEnter linked room top link obj seen own apart
  obtain ⟨pc, r1, m1⟩ := u
  dsimp only at form top1 obj1 at1 kept1 keep cells
  replace keep := frameSlots (n := 32) keep (by decide)
  have own' := own.frame keep apart clear
  have linked' := linked.trace path
  have low : sp - BitVec.ofNat 64 0 = sp := BitVec.sub_zero _
  have ptr := frameKeeps keep (apart.mono_right (.head (k := 8) (by decide)))
  rw [← ptr] at form
  have seen' : GuardSeen p m1 (sp - BitVec.ofNat 64 0) (0 + 32) cell guard :=
    seen.step keep (List.forall_mem_singleton.mpr (by rw [low]; exact .refl)) .refl
  obtain ⟨w, path', pc2, quiet, value, same⟩ : ∃ w, CheckedTrace p ⟨pc, r1, m1⟩ w ∧
      w.pc = hashEntry + 34 ∧ Quiet r1 w ∧
      w.regs 10 = (if Script.isPayToScriptHash code then 1 else 0) ∧ w.mem = m1 := by
    have fail {x : State} (path : CheckedTrace p ⟨pc, r1, m1⟩ x) (at_ : x.pc = hashEntry + 32)
        (quiet : Quiet r1 x) (same : x.mem = m1) (no : Script.isPayToScriptHash code = false) :
        ∃ w, CheckedTrace p ⟨pc, r1, m1⟩ w ∧ w.pc = hashEntry + 34 ∧ Quiet r1 w ∧
          w.regs 10 = (if Script.isPayToScriptHash code then 1 else 0) ∧ w.mem = m1 := by
      obtain ⟨pcX, rX, mX⟩ := x
      dsimp only at at_ same
      subst at_ same
      obtain ⟨w, path', pcW, quietW, zero, same⟩ := hashNone (r := rX) (linked'.trace path)
      exact ⟨w, path.trans path', pcW, fun j mem => (quietW j mem).trans (quiet j mem),
        by rw [zero, no]; rfl, same⟩
    rcases form with ⟨len, form⟩ | ⟨len, at_⟩
    · obtain ⟨x, pathX, pcX, quietX, objX, sameX⟩ := hashFirst linked' own' len
        (own'.head (by omega)) obj1 form
      have eq := hashBytes_eq len
      by_cases one : code[0].toBitVec = 169#8
      · rw [ite_eq_left one] at pcX
        obtain ⟨pcY, rX, mX⟩ := x
        dsimp only at pcX sameX
        subst pcX sameX
        obtain ⟨y, pathY, pcY, quietY, valueY, sameY⟩ := hashRest (r := rX) linked'
          (len ▸ own'.read) (objX one) (own'.byte 1 (by omega)) (own'.byte 22 (by omega))
        have quiet' : Quiet r1 y := fun j mem => (quietY j mem).trans (quietX j mem)
        by_cases two : code[1].toBitVec = 20#8
        · rw [ite_eq_left two] at pcY
          refine ⟨y, pathX.trans pathY, pcY, quiet', ?_, sameY⟩
          rw [valueY two]
          simp only [eq, one, two, true_and]
        · rw [ite_eq_right two] at pcY
          exact fail (pathX.trans pathY) pcY quiet' sameY
            (Bool.eq_false_iff.mpr fun yes => two (eq.mp yes).2.1)
      · rw [ite_eq_right one] at pcX
        exact fail pathX pcX quietX sameX (Bool.eq_false_iff.mpr fun yes => one (eq.mp yes).1)
    · exact fail .refl at_ (fun _ _ => rfl) rfl (by simp [Script.isPayToScriptHash, len])
  obtain ⟨pcW, rW, mW⟩ := w
  dsimp only at pc2 value same
  subst pc2 same
  obtain ⟨x, path3, pc3, top3, kept3, value3, same3⟩ := hashLeave (r := rW) linked' room
    ((quiet 2 (by simp)).trans top1) ((quiet 15 (by simp)).trans at1) seen' cells even
  refine ⟨x, (path.trans path').trans path3, ⟨pc3, top3, fun j mem => ?_⟩,
    value3.trans value, same3 ▸ keep⟩
  exact (kept3 j mem).trans ((quiet j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    mem))).trans (kept1 j mem))

end BtcLean.Impl.ISA.RV64.CoreScriptHash
