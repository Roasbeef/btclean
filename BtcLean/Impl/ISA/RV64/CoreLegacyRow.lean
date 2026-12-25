import BtcLean.Impl.ISA.RV64.CoreLegacyOutput

/-!
  # One pass of the output loop in RV64 legacy signature hashing

  Checked claims:
  * A pass writes the record at its position, except before the signed
    position under SINGLE, where it writes the local blank output.
  * The loop ends after the last record.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (isNone isSingle)
open CoreSha (Service saved)
open Eval.WitnessHash
open X86 (Counts.value Counts.signed Counts.add Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx gp tp off : Word} {m : Memory} {r : Nat → Word} {i j n q : Nat}
  {method : UInt8}

/-- The state at the start of a pass. The jump after a blank output skips
the test of the base type. -/
def PassAt (method : UInt8) (off : Word) : Prop :=
  off = 1172 ∨ off = 1178 ∧ isSingle method.toUInt32 = true

/-- The registers of a pass whose position is already advanced. -/
theorem Rows.advance {a b : Nat → Word} (h : Rows sp tx gp tp i j n a)
    (same : ∀ q ∈ [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 27], b q = a q)
    (index : b 8 = word (j + 1)) (dist : b 9 = word (40 * (j + 1))) :
    Rows sp tx gp tp i (j + 1) n b :=
  ⟨h.toRest.same fun q mem => same q (by
    simp only [List.mem_cons, List.not_mem_nil] at mem ⊢; tauto),
    index, dist, (same 18 (by simp)).trans h.count, (same 19 (by simp)).trans h.three,
    (same 22 (by simp)).trans h.blank, (same 23 (by simp)).trans h.limit,
    (same 24 (by simp)).trans h.amount⟩

/-- These registers are callee-saved. -/
theorem Rows.saved {a b : Nat → Word} (h : Rows sp tx gp tp i j n a)
    (same : ∀ q ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 27], b q = a q) :
    Rows sp tx gp tp i j n b :=
  ⟨h.toRest.same fun q mem => same q (by
    simp only [List.mem_cons, List.not_mem_nil] at mem ⊢; tauto),
    (same 8 (by simp)).trans h.index, (same 9 (by simp)).trans h.dist,
    (same 18 (by simp)).trans h.count, (same 19 (by simp)).trans h.three,
    (same 22 (by simp)).trans h.blank, (same 23 (by simp)).trans h.limit,
    (same 24 (by simp)).trans h.amount⟩

/-- The tests at the start of a pass select the record of the vector. -/
theorem passReal (env : Env p sp m) (live : Rows sp tx gp tp i j n r)
    (loc : Locals m sp i q method) (at_ : PassAt method off)
    (real : isSingle method.toUInt32 = true → j = i) :
    CheckedArrives p ⟨here + off, r, m⟩ (fun t => t.pc = here + 1146 ∧ t.mem = m ∧
      Rows sp tx gp tp i j n t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r8 := live.index
  have r19 := live.three
  have r27 := live.signed
  have test := single_test method
  cases single : isSingle method.toUInt32 with
  | true =>
    have same : (word i == word j) = true := by rw [real single]; exact beq_self_eq_true _
    have test : (fullWord method &&& 31#64 != 3#64) = false := by
      rw [bne, single_test method, single]
      rfl
    rcases at_ with rfl | ⟨rfl, -⟩
    · rv_steps 2 linked ex room [top, r8, r19, r27, loc.kind, test, same] 1146
      exact ⟨_, .refl, rfl, rfl, live.saved (by simp [put_apply])⟩
    · rv_steps 1 linked ex room [top, r8, r19, r27, loc.kind, test, same] 1146
      exact ⟨_, .refl, rfl, rfl, live⟩
  | false =>
    have test : (fullWord method &&& 31#64 != 3#64) = true := by
      rw [bne, single_test method, single]
      rfl
    rcases at_ with rfl | ⟨rfl, no⟩
    · rv_steps 1 linked ex room [top, r8, r19, r27, loc.kind, test] 1146
      exact ⟨_, .refl, rfl, rfl, live.saved (by simp [put_apply])⟩
    · rw [single] at no
      cases no

/-- Before the signed position SINGLE selects the blank output. -/
theorem passBlank (env : Env p sp m) (live : Rows sp tx gp tp i j n r)
    (loc : Locals m sp i q method) (at_ : PassAt method off)
    (single : isSingle method.toUInt32 = true) (other : j ≠ i)
    (one : i < 2 ^ 32) (two : j < 2 ^ 32) :
    CheckedArrives p ⟨here + off, r, m⟩ (fun t => t.pc = here + 1182 ∧ t.mem = m ∧
      Rows sp tx gp tp i j n t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r8 := live.index
  have r19 := live.three
  have r27 := live.signed
  have same : (word i == word j) = false :=
    (Counts.same (n := i) (k := j) (by omega) (by omega)).trans (decide_eq_false (Ne.symm other))
  have test : (fullWord method &&& 31#64 != 3#64) = false := by
    rw [bne, single_test method, single]
    rfl
  rcases at_ with rfl | ⟨rfl, -⟩
  · rv_steps 2 linked ex room [top, r8, r19, r27, loc.kind, test, same] 1146
    exact ⟨_, .refl, rfl, rfl, live.saved (by simp [put_apply])⟩
  · rv_steps 1 linked ex room [top, r8, r19, r27, loc.kind, test, same] 1146
    exact ⟨_, .refl, rfl, rfl, live⟩

/-- The record at the position goes to the serializer. -/
theorem rowReal (env : Env p sp m) (live : Rows sp tx gp tp i j n r) (small : j < 2 ^ 30)
    (header : DataAccess p.readable (tx + 24#64) 8)
    (first : DataAccess p.readable (readLE m (tx + 24#64) 8 + word (40 * j)) 8) :
    CheckedArrives p ⟨here + 1146, r, m⟩ (fun t =>
      Call .output sp t.regs m (sp + mainAt) 1168#64 t ∧
      Rows sp tx gp tp i (j + 1) n t.regs ∧
      t.regs 11 = readLE m (readLE m (tx + 24#64) 8 + word (40 * j)) 8 ∧
      t.regs 12 = readLE m (tx + 24#64) 8 + word (40 * j) + 8#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  have r8 := live.index
  have r9 := live.dist
  have step : word j + 1#64 = word (j + 1) := Counts.add j 1
  have sign := Counts.signed (n := j + 1) (by omega)
  have move : word (40 * j) + 40#64 = word (40 * (j + 1)) := Counts.add (40 * j) 40
  rv_steps 1 linked ex room [r20, r21, r8, r9, step, sign, move]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.advance (by simp [put_apply]) rfl rfl, rfl, rfl⟩

/-- The local blank output. -/
def blankObject (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 4 (storeLE 4 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 512#64) 0#64)
    (sp + 520#64) 0#64) (sp + 528#64) 0#64) (sp + 536#64) 0#64) (sp + 540#64) 0#64)
    (sp + 504#64) 18446744073709551615#64

/-- The blank output is built on the stack and goes to the serializer. -/
theorem rowBlank (env : Env p sp m) (live : Rows sp tx gp tp i j n r) :
    CheckedArrives p ⟨here + 1182, r, m⟩ (fun t =>
      Call .output sp t.regs (blankObject m sp) (sp + mainAt) 1214#64 t ∧
      Rows sp tx gp tp i j n t.regs ∧ t.regs 11 = -1 ∧ t.regs 12 = sp + 512#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r22 := live.blank
  have r24 := live.amount
  rv_steps 7 linked ex room [top, r20, r22, r24]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.saved (by simp [put_apply]), rfl, rfl⟩

/-- After a record the loop goes on or ends. -/
theorem rowNext (env : Env p sp m) (live : Rows sp tx gp tp i j n r) (one : j < 2 ^ 32)
    (two : n < 2 ^ 32) :
    CheckedArrives p ⟨here + 1168, r, m⟩ (fun t =>
      t.pc = here + (if n = j then 710 else 1172) ∧ t.mem = m ∧ t.regs = r) := by
  have linked := env.text.1
  have ex := env.text.2
  have r8 := live.index
  have r18 := live.count
  have test := Counts.same (n := n) (k := j) (by omega) (by omega)
  by_cases done : n = j
  · have test := test.trans (decide_eq_true done)
    rw [ite_eq_left done]
    rv_steps 1 linked ex linked [r8, r18, test] 710 1172
    exact ⟨_, .refl, rfl, rfl, rfl⟩
  · have test := test.trans (decide_eq_false done)
    rw [ite_eq_right done]
    rv_steps 1 linked ex linked [r8, r18, test] 710 1172
    exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- After a blank output the loop goes on or ends. -/
theorem blankNext (env : Env p sp m) (live : Rows sp tx gp tp i j n r) (one : j < 2 ^ 30)
    (two : n < 2 ^ 32) (size : readLE m (sp + 540#64) 4 = 0) :
    CheckedArrives p ⟨here + 1214, r, m⟩ (fun t =>
      t.pc = here + (if n = j + 1 then 710 else 1178) ∧ t.mem = m ∧
      Rows sp tx gp tp i (j + 1) n t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r8 := live.index
  have r9 := live.dist
  have r18 := live.count
  have r23 := live.limit
  have test := Counts.same (n := n) (k := j + 1) (by omega) (by omega)
  have step : word j + 1#64 = word (j + 1) := Counts.add j 1
  have sign := Counts.signed (n := j + 1) (by omega)
  have move : word (40 * j) + 40#64 = word (40 * (j + 1)) := Counts.add (40 * j) 40
  have none : BitVec.signExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  by_cases done : n = j + 1
  · have test : (word n != word (j + 1)) = false := by rw [bne, test, decide_eq_true done]; rfl
    rw [ite_eq_left done]
    rv_steps 3 linked ex room [top, r8, r9, r18, r23, size, none, step, sign, move, test,
      (by decide : ¬ (28 : Nat) < 0)] 710 1178
    exact ⟨_, .refl, rfl, rfl, live.advance (by simp [put_apply]) rfl rfl⟩
  · have test : (word n != word (j + 1)) = true := by rw [bne, test, decide_eq_false done]; rfl
    rw [ite_eq_right done]
    rv_steps 2 linked ex room [top, r8, r9, r18, r23, size, none, step, sign, move, test,
      (by decide : ¬ (28 : Nat) < 0)] 710 1178
    exact ⟨_, .refl, rfl, rfl, live.advance (by simp [put_apply]) rfl rfl⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
