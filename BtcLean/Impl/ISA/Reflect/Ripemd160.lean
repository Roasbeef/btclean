import BtcLean.Crypto.Ripemd160
import BtcLean.Impl.ISA.Reflect.Sha256

/-!
  # The RIPEMD-160 compression function on expressions

  Checked claims:
  * The compression function of the specification is a loop over two lines.
  * The same loop on expressions gives expressions for its result.
-/

namespace BtcLean.Impl.ISA.Reflect.Ripemd160

open BtcLean.Ripemd160 (compress rotl roundFunction leftOrder rightOrder leftShift rightShift
  leftConstant rightConstant)
open BtcLean.Impl.ISA.Reflect.Sha256 (at_ Is)

/-- The five working variables of a line, a to e. -/
abbrev Five (α : Type) := α × α × α × α × α

/-- One step of a line with its message word, constant and rotation. -/
def step (j : Nat) (w k n : UInt32) (s : Five UInt32) : Five UInt32 :=
  (s.2.2.2.2, rotl (s.1 + roundFunction j s.2.1 s.2.2.1 s.2.2.2.1 + w + k) n + s.2.2.2.2, s.2.1,
    rotl s.2.2.1 10, s.2.2.2.1)

/-- One step of both lines. -/
def round (block : Array UInt32) (s : Five UInt32 × Five UInt32) (j : Nat) :
    Five UInt32 × Five UInt32 :=
  (step j block[leftOrder[j]!]! (leftConstant j) leftShift[j]! s.1,
    step (79 - j) block[rightOrder[j]!]! (rightConstant j) rightShift[j]! s.2)

/-- The variables of both lines in one tuple. -/
private abbrev flat (s : Five UInt32 × Five UInt32) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × Five UInt32 :=
  (s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2, s.2)

private theorem flat_fold {f : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × Five UInt32 → Nat →
      UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × Five UInt32}
    {g : Five UInt32 × Five UInt32 → Nat → Five UInt32 × Five UInt32}
    (same : ∀ s j, f (flat s) j = flat (g s j)) (l : List Nat) (s : Five UInt32 × Five UInt32) :
    l.foldl f (flat s) = flat (l.foldl g s) := by
  induction l generalizing s with
  | nil => rfl
  | cons j rest ih => rw [List.foldl_cons, List.foldl_cons, same, ih]

/-- The compression function is a loop over the steps. -/
theorem compress_eq (s block : Array UInt32) : compress s block =
    let first := (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!)
    let r := (List.range' 0 80).foldl (round block) (first, first)
    #[s[1]! + r.1.2.2.1 + r.2.2.2.2.1, s[2]! + r.1.2.2.2.1 + r.2.2.2.2.2,
      s[3]! + r.1.2.2.2.2 + r.2.1, s[4]! + r.1.1 + r.2.2.1, s[0]! + r.1.2.1 + r.2.2.2.1] := by
  have size (m n : Nat) : ([m:n] : Std.Legacy.Range).size = n - m := by
    simp [Std.Legacy.Range.size]
  simp only [compress, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_pure, pure_bind, size, Nat.reduceSub]
  rw [flat_fold (g := round block) (fun _ _ => rfl) _
    ((s[0]!, s[1]!, s[2]!, s[3]!, s[4]!), (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!))]

/-- The nonlinear function of a step. Its operands are the arguments 1 to 3. -/
def functionTerm (j : Nat) : Term :=
  if j < 16 then .xor (.xor (.arg 1) (.arg 2)) (.arg 3)
  else if j < 32 then .or (.and (.arg 1) (.arg 2)) (.and (.not (.arg 1)) (.arg 3))
  else if j < 48 then .xor (.or (.arg 1) (.not (.arg 2))) (.arg 3)
  else if j < 64 then .or (.and (.arg 1) (.arg 3)) (.and (.arg 2) (.not (.arg 3)))
  else .xor (.arg 1) (.or (.arg 2) (.not (.arg 3)))

/-- The new word of a step. The arguments are the working variables and the message word. -/
def stepTerm (j k n : Nat) : Term :=
  .add (.rotate (32 - n) (.add (.add (.add (.arg 0) (functionTerm j)) (.arg 5)) (.const k)))
    (.arg 4)

/-- The other word that a step rotates. -/
def tenTerm : Term := .rotate 22 (.arg 0)

/-- The sum of a chaining word and one word of each line. -/
def totalTerm : Term := .add (.add (.arg 0) (.arg 1)) (.arg 2)

/-- One step of a line on expressions. -/
def stepRun (t : Table) (j : Nat) (w : Expr) (k n : UInt32) (s : Five Expr) :
    Result (Five Expr) :=
  let (a, b, c, d, e) := s
  ((stepTerm j k.toNat n.toNat).run t [a, b, c, d, e, w]).bind fun x =>
    (tenTerm.run t [c]).bind fun y => .ok (e, x, b, y, d)

/-- One step of both lines on expressions. -/
def roundRun (t : Table) (block : List Expr) (s : Five Expr × Five Expr) (j : Nat) :
    Result (Five Expr × Five Expr) :=
  (stepRun t j (at_ block leftOrder[j]!) (leftConstant j) leftShift[j]! s.1).bind fun x =>
    (stepRun t (79 - j) (at_ block rightOrder[j]!) (rightConstant j) rightShift[j]! s.2).bind
      fun y => .ok (x, y)

/-- The compression function on expressions. -/
def compressRun (t : Table) (s block : List Expr) : Result (List Expr) :=
  let first := (at_ s 0, at_ s 1, at_ s 2, at_ s 3, at_ s 4)
  (Result.fold (roundRun t block) (List.range' 0 80) (first, first)).bind fun r =>
    (totalTerm.run t [at_ s 1, r.1.2.2.1, r.2.2.2.2.1]).bind fun a =>
    (totalTerm.run t [at_ s 2, r.1.2.2.2.1, r.2.2.2.2.2]).bind fun b =>
    (totalTerm.run t [at_ s 3, r.1.2.2.2.2, r.2.1]).bind fun c =>
    (totalTerm.run t [at_ s 4, r.1.1, r.2.2.1]).bind fun d =>
    (totalTerm.run t [at_ s 0, r.1.2.1, r.2.2.2.1]).bind fun e => .ok [a, b, c, d, e]

variable {t : Table} {A : Assignment}

/-- A rotation to the left is a rotation to the right. -/
theorem rotl_right (x n : UInt32) (lt : n.toNat < 32) :
    (rotl x n).toBitVec = x.toBitVec.rotateRight (32 - n.toNat) := by
  obtain ⟨m, eq⟩ : ∃ m, n.toNat = m := ⟨_, rfl⟩
  obtain rfl : n = UInt32.ofNat m := by rw [← eq, UInt32.ofNat_toNat]
  rw [eq] at lt ⊢
  clear eq
  interval_cases m <;> simp only [rotl, Nat.reduceSub, UInt32.reduceOfNat] <;> bv_decide

private theorem function_value (j : Nat) (a b c d e w : UInt32) :
    (functionTerm j).value [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec, e.toBitVec,
      w.toBitVec] = (roundFunction j b c d).toBitVec := by
  unfold functionTerm roundFunction
  split_ifs <;> simp only [Term.value, nth] <;> rfl

private theorem step_word {x : Expr} {j : Nat} {a b c d e w k n : UInt32}
    {a' b' c' d' e' w' : Expr} (ready : t.Ready) (small : n.toNat < 32)
    (run : (stepTerm j k.toNat n.toNat).run t [a', b', c', d', e', w'] = .ok x) (ha : Is t A a a')
    (hb : Is t A b b') (hc : Is t A c c') (hd : Is t A d d') (he : Is t A e e')
    (hw : Is t A w w') : Is t A (rotl (a + roundFunction j b c d + w + k) n + e) x := by
  rw [Is, Term.run_den ready run]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, he, hw, stepTerm, Term.value]
  rw [function_value, UInt32.toBitVec_add, rotl_right _ _ small]
  simp [nth]

private theorem ten_word {x : Expr} {c : UInt32} {c' : Expr} (ready : t.Ready)
    (run : tenTerm.run t [c'] = .ok x) (hc : Is t A c c') : Is t A (rotl c 10) x := by
  rw [Is, Term.run_den ready run]
  simp only [List.map_cons, List.map_nil, hc, tenTerm, Term.value, nth, rotl]
  bv_decide

private theorem total_word {x : Expr} {a b c : UInt32} {a' b' c' : Expr} (ready : t.Ready)
    (run : totalTerm.run t [a', b', c'] = .ok x) (ha : Is t A a a') (hb : Is t A b b')
    (hc : Is t A c c') : Is t A (a + b + c) x := by
  rw [Is, Term.run_den ready run]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, totalTerm, Term.value, nth]
  rfl

/-- The working variables of a line have the values of the words. -/
structure Working (t : Table) (A : Assignment) (x : Five UInt32) (v : Five Expr) : Prop where
  /-- Variable a. -/
  a : Is t A x.1 v.1
  /-- Variable b. -/
  b : Is t A x.2.1 v.2.1
  /-- Variable c. -/
  c : Is t A x.2.2.1 v.2.2.1
  /-- Variable d. -/
  d : Is t A x.2.2.2.1 v.2.2.2.1
  /-- Variable e. -/
  e : Is t A x.2.2.2.2 v.2.2.2.2

private theorem step_run {j : Nat} {w k n : UInt32} {w' : Expr} {x : Five UInt32}
    {s s' : Five Expr} (ready : t.Ready) (small : n.toNat < 32) (hw : Is t A w w')
    (old : Working t A x s) (h : stepRun t j w' k n s = .ok s') :
    Working t A (step j w k n x) s' := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨q, hq, h⟩ := Result.of_bind h
  cases h
  exact ⟨old.e, step_word ready small hp old.a old.b old.c old.d old.e hw, old.b,
    ten_word ready hq old.c, old.d⟩

private theorem shifts (j : Nat) : leftShift[j]!.toNat < 32 ∧ rightShift[j]!.toNat < 32 := by
  by_cases lt : j < 80
  · revert j
    decide +kernel
  · rw [getElem!_neg _ _ (by simpa [leftShift] using lt),
      getElem!_neg _ _ (by simpa [rightShift] using lt)]
    decide

/-- The compression function on expressions describes the one on words. -/
theorem compress_run {state block : Array UInt32} {s b r : List Expr} (ready : t.Ready)
    (hs : Words t A state s) (hb : Words t A block b) (h : compressRun t s b = .ok r) :
    Words t A (compress state block) r := by
  obtain ⟨v, rounds, h⟩ := Result.of_bind h
  have one : ∀ j (s : Five Expr × Five Expr) (x : Five UInt32 × Five UInt32) s',
      Working t A x.1 s.1 ∧ Working t A x.2 s.2 → roundRun t b s j = .ok s' →
      Working t A (round block x j).1 s'.1 ∧ Working t A (round block x j).2 s'.2 := by
    intro j s x s' old h
    obtain ⟨p, hp, h⟩ := Result.of_bind h
    obtain ⟨q, hq, h⟩ := Result.of_bind h
    cases h
    exact ⟨step_run ready (shifts j).1 (hb.den _) old.1 hp,
      step_run ready (shifts j).2 (hb.den _) old.2 hq⟩
  have first : Working t A (state[0]!, state[1]!, state[2]!, state[3]!, state[4]!)
      (at_ s 0, at_ s 1, at_ s 2, at_ s 3, at_ s 4) :=
    ⟨hs.den 0, hs.den 1, hs.den 2, hs.den 3, hs.den 4⟩
  have last := Result.fold_sound one (c := (_, _)) ⟨first, first⟩ rounds
  obtain ⟨a, ha, h⟩ := Result.of_bind h
  obtain ⟨b', hb', h⟩ := Result.of_bind h
  obtain ⟨c, hc, h⟩ := Result.of_bind h
  obtain ⟨d, hd, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  cases h
  rw [compress_eq]
  dsimp only
  generalize (List.range' 0 80).foldl (round block) _ = x at last ⊢
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => exact total_word ready ha (hs.den 1) last.1.c last.2.d
  | 1 => exact total_word ready hb' (hs.den 2) last.1.d last.2.e
  | 2 => exact total_word ready hc (hs.den 3) last.1.e last.2.a
  | 3 => exact total_word ready hd (hs.den 4) last.1.a last.2.b
  | 4 => exact total_word ready he (hs.den 0) last.1.b last.2.c
  | i + 5 =>
    rw [getElem!_neg _ _ (by simp)]
    change A.den t (nth (.const 0) i []) = _
    cases i <;> rfl

end BtcLean.Impl.ISA.Reflect.Ripemd160
