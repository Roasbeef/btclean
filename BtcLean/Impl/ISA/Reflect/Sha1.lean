import BtcLean.Crypto.Sha1
import BtcLean.Impl.ISA.Reflect.Sha256

/-!
  # The SHA-1 compression function on expressions

  Checked claims:
  * The compression function of the specification is a loop over two arrays.
  * The same loop on expressions gives expressions for its result.
-/

namespace BtcLean.Impl.ISA.Reflect.Sha1

open BtcLean.Sha1 (compress rotl)
open BtcLean.Impl.ISA.Reflect.Sha256 (at_ Is)

/-- The five working variables, a to e. -/
abbrev Five (α : Type) := α × α × α × α × α

/-- The message schedule of the specification. -/
def schedule (block : Array UInt32) : Array UInt32 :=
  (List.range' 16 64).foldl (fun w i => w.set! i
    (rotl (w[i - 3]! ^^^ w[i - 8]! ^^^ w[i - 14]! ^^^ w[i - 16]!) 1))
    ((List.range' 0 16).foldl (fun w i => w.set! i block[i]!) (Array.replicate 80 0))

/-- The nonlinear function and the constant of a round. -/
def choice (i : Nat) (b c d : UInt32) : UInt32 × UInt32 :=
  if i < 20 then ((b &&& c) ||| (~~~b &&& d), 0x5A827999)
  else if i < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
  else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
  else (b ^^^ c ^^^ d, 0xCA62C1D6)

/-- One round of the specification. -/
def round (w : Array UInt32) (s : Five UInt32) (i : Nat) : Five UInt32 :=
  (rotl s.1 5 + (choice i s.2.1 s.2.2.1 s.2.2.2.1).1 + s.2.2.2.2 +
    (choice i s.2.1 s.2.2.1 s.2.2.2.1).2 + w[i]!, s.1, rotl s.2.1 30, s.2.2.1, s.2.2.2.1)

/-- The compression function is a loop over the rounds. -/
theorem compress_eq (s block : Array UInt32) : compress s block =
    let r := (List.range' 0 80).foldl (round (schedule block))
      (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!)
    #[s[0]! + r.1, s[1]! + r.2.1, s[2]! + r.2.2.1, s[3]! + r.2.2.2.1, s[4]! + r.2.2.2.2] := by
  have size (m n : Nat) : ([m:n] : Std.Legacy.Range).size = n - m := by
    simp [Std.Legacy.Range.size]
  simp only [compress, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_pure, pure_bind, size, Nat.reduceSub, schedule]
  delta round choice
  dsimp only

/-- The new word of the message schedule. -/
def scheduleTerm : Term :=
  .rotate 31 (.xor (.xor (.xor (.arg 0) (.arg 1)) (.arg 2)) (.arg 3))

/-- The nonlinear function of a round. Its operands are the arguments 1 to 3. -/
def choiceTerm (i : Nat) : Term :=
  if i < 20 then .or (.and (.arg 1) (.arg 2)) (.and (.not (.arg 1)) (.arg 3))
  else if i < 40 then .xor (.xor (.arg 1) (.arg 2)) (.arg 3)
  else if i < 60 then .or (.or (.and (.arg 1) (.arg 2)) (.and (.arg 1) (.arg 3)))
    (.and (.arg 2) (.arg 3))
  else .xor (.xor (.arg 1) (.arg 2)) (.arg 3)

/-- The constant of a round. -/
def constantTerm (i : Nat) : Term :=
  if i < 20 then .const 0x5A827999 else if i < 40 then .const 0x6ED9EBA1
  else if i < 60 then .const 0x8F1BBCDC else .const 0xCA62C1D6

/-- The new word of a round. The arguments are the working variables and the message word. -/
def roundTerm (i : Nat) : Term :=
  .add (.add (.add (.add (.rotate 27 (.arg 0)) (choiceTerm i)) (.arg 4)) (constantTerm i)) (.arg 5)

/-- The other word that a round rotates. -/
def thirtyTerm : Term := .rotate 2 (.arg 0)

/-- The message schedule on expressions. -/
def scheduleRun (t : Table) (block : List Expr) : Result (List Expr) :=
  Result.fold (fun w i => (scheduleTerm.run t [at_ w (i - 3), at_ w (i - 8), at_ w (i - 14),
    at_ w (i - 16)]).bind fun e => .ok (update e i w)) (List.range' 16 64)
    ((List.range' 0 16).foldl (fun w i => update (at_ block i) i w)
      (List.replicate 80 (.const 0)))

/-- One round on expressions. -/
def roundRun (t : Table) (w : List Expr) (s : Five Expr) (i : Nat) : Result (Five Expr) :=
  let (a, b, c, d, e) := s
  ((roundTerm i).run t [a, b, c, d, e, at_ w i]).bind fun x =>
    (thirtyTerm.run t [b]).bind fun y => .ok (x, a, y, c, d)

/-- The compression function on expressions. -/
def compressRun (t : Table) (s block : List Expr) : Result (List Expr) :=
  (scheduleRun t block).bind fun w =>
    (Result.fold (roundRun t w) (List.range' 0 80) (at_ s 0, at_ s 1, at_ s 2, at_ s 3,
      at_ s 4)).bind fun r =>
    let (a, b, c, d, e) := r
    (t.add (at_ s 0) a).bind fun a => (t.add (at_ s 1) b).bind fun b =>
    (t.add (at_ s 2) c).bind fun c => (t.add (at_ s 3) d).bind fun d =>
    (t.add (at_ s 4) e).bind fun e => .ok [a, b, c, d, e]

variable {t : Table} {A : Assignment}

private theorem schedule_word {e : Expr} {x y z w : UInt32} {a b c d : Expr} (ready : t.Ready)
    (h : scheduleTerm.run t [a, b, c, d] = .ok e) (ha : Is t A x a) (hb : Is t A y b)
    (hc : Is t A z c) (hd : Is t A w d) : Is t A (rotl (x ^^^ y ^^^ z ^^^ w) 1) e := by
  rw [Is, Term.run_den ready h]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, scheduleTerm, Term.value, nth, rotl]
  bv_decide

private theorem schedule_run {block : Array UInt32} {es w : List Expr} (ready : t.Ready)
    (held : Words t A block es) (h : scheduleRun t es = .ok w) : Words t A (schedule block) w := by
  refine Result.fold_sound (R := fun e a => Words t A a e) ?_ ?_ h
  · intro i es ws es' old h
    obtain ⟨e, term, h⟩ := Result.of_bind h
    cases h
    exact old.set i (schedule_word ready term (old.den _) (old.den _) (old.den _) (old.den _))
  · generalize List.range' 0 16 = l
    have := Words.zeros (t := t) (A := A) 80
    generalize Array.replicate 80 (0 : UInt32) = ws at this ⊢
    generalize List.replicate 80 (Expr.const 0) = es' at this ⊢
    induction l generalizing ws es' with
    | nil => exact this
    | cons i rest ih => exact ih _ _ (this.set i (held.den i))

private theorem choice_value (i : Nat) (a b c d e w : UInt32) :
    (choiceTerm i).value [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec, e.toBitVec,
      w.toBitVec] = (choice i b c d).1.toBitVec ∧
    (constantTerm i).value [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec, e.toBitVec,
      w.toBitVec] = (choice i b c d).2.toBitVec := by
  unfold choiceTerm constantTerm choice
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem round_word {x : Expr} {i : Nat} {a b c d e w : UInt32} {a' b' c' d' e' w' : Expr}
    (ready : t.Ready) (run : (roundTerm i).run t [a', b', c', d', e', w'] = .ok x)
    (ha : Is t A a a') (hb : Is t A b b') (hc : Is t A c c') (hd : Is t A d d')
    (he : Is t A e e') (hw : Is t A w w') :
    Is t A (rotl a 5 + (choice i b c d).1 + e + (choice i b c d).2 + w) x := by
  rw [Is, Term.run_den ready run]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, he, hw, roundTerm, Term.value]
  rw [(choice_value ..).1, (choice_value ..).2]
  simp only [nth, rotl]
  bv_decide

private theorem thirty_word {x : Expr} {c : UInt32} {c' : Expr} (ready : t.Ready)
    (run : thirtyTerm.run t [c'] = .ok x) (hc : Is t A c c') : Is t A (rotl c 30) x := by
  rw [Is, Term.run_den ready run]
  simp only [List.map_cons, List.map_nil, hc, thirtyTerm, Term.value, nth, rotl]
  bv_decide

private theorem add_word {x y z : Expr} {a b : UInt32} (ready : t.Ready) (h : t.add x y = .ok z)
    (hx : Is t A a x) (hy : Is t A b y) : Is t A (a + b) z := by
  rw [Is, Assignment.den, Table.add_den ready h]
  change A.den t x + A.den t y = _
  rw [hx, hy]
  rfl

/-- The working variables have the values of the words. -/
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

private theorem round_run {w : Array UInt32} {es : List Expr} (ready : t.Ready)
    (sched : Words t A w es) (i : Nat) (s : Five Expr) (x : Five UInt32) (s' : Five Expr)
    (old : Working t A x s) (h : roundRun t es s i = .ok s') : Working t A (round w x i) s' := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨q, hq, h⟩ := Result.of_bind h
  cases h
  exact ⟨round_word ready hp old.a old.b old.c old.d old.e (sched.den i), old.a,
    thirty_word ready hq old.b, old.c, old.d⟩

/-- The compression function on expressions describes the one on words. -/
theorem compress_run {state block : Array UInt32} {s b r : List Expr} (ready : t.Ready)
    (hs : Words t A state s) (hb : Words t A block b) (h : compressRun t s b = .ok r) :
    Words t A (compress state block) r := by
  obtain ⟨w, sched, h⟩ := Result.of_bind h
  obtain ⟨v, rounds, h⟩ := Result.of_bind h
  have last := Result.fold_sound (R := fun e x => Working t A x e)
    (fun i e x e' => round_run ready (schedule_run ready hb sched) i e x e')
    (c := (state[0]!, state[1]!, state[2]!, state[3]!, state[4]!))
    ⟨hs.den 0, hs.den 1, hs.den 2, hs.den 3, hs.den 4⟩ rounds
  obtain ⟨a, ha, h⟩ := Result.of_bind h
  obtain ⟨b', hb', h⟩ := Result.of_bind h
  obtain ⟨c, hc, h⟩ := Result.of_bind h
  obtain ⟨d, hd, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  cases h
  rw [compress_eq]
  generalize (List.range' 0 80).foldl (round (schedule block)) _ = x at last ⊢
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => exact add_word ready ha (hs.den 0) last.a
  | 1 => exact add_word ready hb' (hs.den 1) last.b
  | 2 => exact add_word ready hc (hs.den 2) last.c
  | 3 => exact add_word ready hd (hs.den 3) last.d
  | 4 => exact add_word ready he (hs.den 4) last.e
  | i + 5 =>
    rw [getElem!_neg _ _ (by simp)]
    change A.den t (nth (.const 0) i []) = _
    cases i <;> rfl

/-- The working variables after the last round, without the final sums. -/
def roundsRun (t : Table) (s block : List Expr) : Result (List Expr) :=
  (scheduleRun t block).bind fun w =>
    (Result.fold (roundRun t w) (List.range' 0 80) (at_ s 0, at_ s 1, at_ s 2, at_ s 3,
      at_ s 4)).bind fun r => .ok [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2]

/-- The compression function adds the old state to the last working variables. -/
theorem rounds_run {state block : Array UInt32} {s b r : List Expr} (ready : t.Ready)
    (hs : Words t A state s) (hb : Words t A block b) (h : roundsRun t s b = .ok r) :
    ∀ k < 5, ((compress state block)[k]!).toBitVec =
      (state[k]!).toBitVec + A.den t (nth (.const 0) k r) := by
  obtain ⟨w, sched, h⟩ := Result.of_bind h
  obtain ⟨v, rounds, h⟩ := Result.of_bind h
  have last := Result.fold_sound (R := fun e x => Working t A x e)
    (fun i e x e' => round_run ready (schedule_run ready hb sched) i e x e')
    (c := (state[0]!, state[1]!, state[2]!, state[3]!, state[4]!))
    ⟨hs.den 0, hs.den 1, hs.den 2, hs.den 3, hs.den 4⟩ rounds
  cases h
  rw [compress_eq]
  generalize (List.range' 0 80).foldl (round (schedule block)) _ = x at last ⊢
  intro k lt
  match k with
  | 0 => exact congrArg (_ + ·) last.a.symm
  | 1 => exact congrArg (_ + ·) last.b.symm
  | 2 => exact congrArg (_ + ·) last.c.symm
  | 3 => exact congrArg (_ + ·) last.d.symm
  | 4 => exact congrArg (_ + ·) last.e.symm
  | k + 5 => omega

end BtcLean.Impl.ISA.Reflect.Sha1
