import BtcLean.Crypto.Sha256
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # The SHA-256 compression function on expressions

  Checked claims:
  * The compression function of the specification is a loop over two arrays.
  * The same loop on expressions gives expressions for its result.
-/

namespace BtcLean.Impl.ISA.Symbolic.Sha256

open BtcLean.Sha256 (compress rotr roundConstants)

/-- The eight working variables, a to h. -/
abbrev Eight (α : Type) := α × α × α × α × α × α × α × α

/-- The message schedule of the specification. -/
def schedule (block : Array UInt32) : Array UInt32 :=
  (List.range' 16 48).foldl (fun w i => w.set! i
    (w[i - 16]! + (rotr w[i - 15]! 7 ^^^ rotr w[i - 15]! 18 ^^^ w[i - 15]! >>> 3) + w[i - 7]! +
      (rotr w[i - 2]! 17 ^^^ rotr w[i - 2]! 19 ^^^ w[i - 2]! >>> 10)))
    ((List.range' 0 16).foldl (fun w i => w.set! i block[i]!) (Array.replicate 64 0))

/-- The first temporary word of a round. -/
def first (w : Array UInt32) (e f g h : UInt32) (i : Nat) : UInt32 :=
  h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + (e &&& f ^^^ ~~~e &&& g) + roundConstants[i]! + w[i]!

/-- The second temporary word of a round. -/
def second (a b c : UInt32) : UInt32 :=
  (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + (a &&& b ^^^ a &&& c ^^^ b &&& c)

/-- One round of the specification. -/
def round (w : Array UInt32) (s : Eight UInt32) (i : Nat) : Eight UInt32 :=
  let t1 := first w s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 i
  (t1 + second s.1 s.2.1 s.2.2.1, s.1, s.2.1, s.2.2.1, s.2.2.2.1 + t1, s.2.2.2.2.1,
    s.2.2.2.2.2.1, s.2.2.2.2.2.2.1)

/-- The compression function is a loop over the rounds. -/
theorem compress_eq (s block : Array UInt32) : compress s block =
    let r := (List.range' 0 64).foldl (round (schedule block))
      (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!, s[7]!)
    #[s[0]! + r.1, s[1]! + r.2.1, s[2]! + r.2.2.1, s[3]! + r.2.2.2.1, s[4]! + r.2.2.2.2.1,
      s[5]! + r.2.2.2.2.2.1, s[6]! + r.2.2.2.2.2.2.1, s[7]! + r.2.2.2.2.2.2.2] := by
  have size (m n : Nat) : ([m:n] : Std.Legacy.Range).size = n - m := by
    simp [Std.Legacy.Range.size]
  simp only [compress, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_pure, pure_bind, size, Nat.reduceSub, schedule]
  delta round first second
  dsimp only

/-- The sum in the message schedule. -/
def scheduleTerm : Term :=
  .add (.add (.add (.arg 0) (.xor (.xor (.rotate 7 (.arg 1)) (.rotate 18 (.arg 1)))
    (.shift 3 (.arg 1)))) (.arg 2)) (.xor (.xor (.rotate 17 (.arg 3)) (.rotate 19 (.arg 3)))
      (.shift 10 (.arg 3)))

/-- The formula of the first temporary word. -/
def firstTerm : Term :=
  .add (.add (.add (.add (.arg 3) (.xor (.xor (.rotate 6 (.arg 0)) (.rotate 11 (.arg 0)))
    (.rotate 25 (.arg 0)))) (.xor (.and (.arg 0) (.arg 1)) (.and (.not (.arg 0)) (.arg 2))))
      (.arg 4)) (.arg 5)

/-- The formula of the second temporary word. -/
def secondTerm : Term :=
  .add (.xor (.xor (.rotate 2 (.arg 0)) (.rotate 13 (.arg 0))) (.rotate 22 (.arg 0)))
    (.xor (.xor (.and (.arg 0) (.arg 1)) (.and (.arg 0) (.arg 2))) (.and (.arg 1) (.arg 2)))

/-- An element of a list of expressions. -/
def at_ (es : List Expr) (i : Nat) : Expr := nth (.const 0) i es

/-- The message schedule on expressions. -/
def scheduleRun (t : Table) (block : List Expr) : Result (List Expr) :=
  Result.fold (fun w i => (scheduleTerm.run t [at_ w (i - 16), at_ w (i - 15), at_ w (i - 7),
    at_ w (i - 2)]).bind fun e => .ok (update e i w)) (List.range' 16 48)
    ((List.range' 0 16).foldl (fun w i => update (at_ block i) i w)
      (List.replicate 64 (.const 0)))

/-- One round on expressions. The constants come as a list. -/
def roundRun (t : Table) (ks w : List Expr) (s : Eight Expr) (i : Nat) : Result (Eight Expr) :=
  let (a, b, c, d, e, f, g, h) := s
  (firstTerm.run t [e, f, g, h, at_ ks i, at_ w i]).bind fun x =>
    (secondTerm.run t [a, b, c]).bind fun y => (t.add x y).bind fun a' =>
      (t.add d x).bind fun e' => .ok (a', a, b, c, e', e, f, g)

/-- The round constants as expressions. -/
def constants : List Expr := roundConstants.toList.map fun k => .const k.toNat

/-- The compression function on expressions. -/
def compressRun (t : Table) (s block : List Expr) : Result (List Expr) :=
  (scheduleRun t block).bind fun w =>
    (Result.fold (roundRun t constants w) (List.range' 0 64) (at_ s 0, at_ s 1, at_ s 2, at_ s 3,
      at_ s 4, at_ s 5, at_ s 6, at_ s 7)).bind fun r =>
    let (a, b, c, d, e, f, g, h) := r
    (t.add (at_ s 0) a).bind fun a => (t.add (at_ s 1) b).bind fun b =>
    (t.add (at_ s 2) c).bind fun c => (t.add (at_ s 3) d).bind fun d =>
    (t.add (at_ s 4) e).bind fun e => (t.add (at_ s 5) f).bind fun f =>
    (t.add (at_ s 6) g).bind fun g => (t.add (at_ s 7) h).bind fun h =>
    .ok [a, b, c, d, e, f, g, h]

variable {t : Table} {A : Assignment}

/-- The expression has the value of the word. -/
abbrev Is (t : Table) (A : Assignment) (w : UInt32) (e : Expr) : Prop := A.den t e = w.toBitVec

private theorem schedule_word {e : Expr} {x y z w : UInt32} {a b c d : Expr} (ready : t.Ready)
    (h : scheduleTerm.run t [a, b, c, d] = .ok e) (ha : Is t A x a) (hb : Is t A y b)
    (hc : Is t A z c) (hd : Is t A w d) :
    Is t A (x + (rotr y 7 ^^^ rotr y 18 ^^^ y >>> 3) + z +
      (rotr w 17 ^^^ rotr w 19 ^^^ w >>> 10)) e := by
  rw [Is, Term.run_den ready h]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, scheduleTerm, Term.value, nth, rotr]
  bv_decide

private theorem schedule_run {block : Array UInt32} {es w : List Expr} (ready : t.Ready)
    (held : Words t A block es) (h : scheduleRun t es = .ok w) : Words t A (schedule block) w := by
  refine Result.fold_sound (R := fun e a => Words t A a e) ?_ ?_ h
  · intro i es ws es' old h
    obtain ⟨e, term, h⟩ := Result.of_bind h
    cases h
    exact old.set i (schedule_word ready term (old.den _) (old.den _) (old.den _) (old.den _))
  · generalize List.range' 0 16 = l
    have := Words.zeros (t := t) (A := A) 64
    generalize Array.replicate 64 (0 : UInt32) = ws at this ⊢
    generalize List.replicate 64 (Expr.const 0) = es' at this ⊢
    induction l generalizing ws es' with
    | nil => exact this
    | cons i rest ih => exact ih _ _ (this.set i (held.den i))

private theorem constants_words : Words t A roundConstants constants where
  size := by simp [constants]
  den i := by
    have same : ∀ (l : List UInt32) (i : Nat), A.den t (nth (.const 0) i
        (l.map fun k => .const k.toNat)) = (l[i]?.getD 0).toBitVec := by
      intro l
      induction l with
      | nil => intro i; cases i <;> rfl
      | cons k rest ih =>
        intro i
        cases i with
        | zero =>
          change BitVec.ofNat 32 k.toNat = k.toBitVec
          simp
        | succ i => simpa [nth] using ih i
    rw [constants, same, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_toList]
    rfl

private theorem first_word {x : Expr} {e f g h k w : UInt32} {e' f' g' h' k' w' : Expr}
    (ready : t.Ready) (run : firstTerm.run t [e', f', g', h', k', w'] = .ok x) (he : Is t A e e')
    (hf : Is t A f f') (hg : Is t A g g') (hh : Is t A h h') (hk : Is t A k k')
    (hw : Is t A w w') : Is t A (h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) +
      (e &&& f ^^^ ~~~e &&& g) + k + w) x := by
  rw [Is, Term.run_den ready run]
  simp only [List.map_cons, List.map_nil, he, hf, hg, hh, hk, hw, firstTerm, Term.value, nth, rotr]
  bv_decide

private theorem second_word {x : Expr} {a b c : UInt32} {a' b' c' : Expr}
    (ready : t.Ready) (run : secondTerm.run t [a', b', c'] = .ok x) (ha : Is t A a a')
    (hb : Is t A b b') (hc : Is t A c c') : Is t A (second a b c) x := by
  rw [Is, Term.run_den ready run]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, secondTerm, Term.value, nth, rotr, second]
  bv_decide

private theorem add_word {x y z : Expr} {a b : UInt32} (ready : t.Ready) (h : t.add x y = .ok z)
    (hx : Is t A a x) (hy : Is t A b y) : Is t A (a + b) z := by
  rw [Is, Assignment.den, Table.add_den ready h]
  change A.den t x + A.den t y = _
  rw [hx, hy]
  rfl

/-- The working variables have the values of the words. -/
structure Working (t : Table) (A : Assignment) (x : Eight UInt32) (v : Eight Expr) : Prop where
  /-- Variable a. -/
  a : Is t A x.1 v.1
  /-- Variable b. -/
  b : Is t A x.2.1 v.2.1
  /-- Variable c. -/
  c : Is t A x.2.2.1 v.2.2.1
  /-- Variable d. -/
  d : Is t A x.2.2.2.1 v.2.2.2.1
  /-- Variable e. -/
  e : Is t A x.2.2.2.2.1 v.2.2.2.2.1
  /-- Variable f. -/
  f : Is t A x.2.2.2.2.2.1 v.2.2.2.2.2.1
  /-- Variable g. -/
  g : Is t A x.2.2.2.2.2.2.1 v.2.2.2.2.2.2.1
  /-- Variable h. -/
  h : Is t A x.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2

private theorem round_run {w : Array UInt32} {es : List Expr} (ready : t.Ready)
    (sched : Words t A w es) (i : Nat) (s : Eight Expr) (x : Eight UInt32) (s' : Eight Expr)
    (old : Working t A x s) (h : roundRun t constants es s i = .ok s') :
    Working t A (round w x i) s' := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨q, hq, h⟩ := Result.of_bind h
  obtain ⟨a', ha, h⟩ := Result.of_bind h
  obtain ⟨e', he, h⟩ := Result.of_bind h
  cases h
  have one := first_word ready hp old.e old.f old.g old.h (constants_words.den i) (sched.den i)
  have two := second_word ready hq old.a old.b old.c
  exact ⟨add_word ready ha one two, old.a, old.b, old.c, add_word ready he old.d one, old.e,
    old.f, old.g⟩

/-- The compression function on expressions describes the one on words. -/
theorem compress_run {state block : Array UInt32} {s b r : List Expr} (ready : t.Ready)
    (hs : Words t A state s) (hb : Words t A block b) (h : compressRun t s b = .ok r) :
    Words t A (compress state block) r := by
  obtain ⟨w, sched, h⟩ := Result.of_bind h
  obtain ⟨v, rounds, h⟩ := Result.of_bind h
  have last := Result.fold_sound (R := fun e x => Working t A x e)
    (fun i e x e' => round_run ready (schedule_run ready hb sched) i e x e')
    (c := (state[0]!, state[1]!, state[2]!, state[3]!, state[4]!, state[5]!, state[6]!, state[7]!))
    ⟨hs.den 0, hs.den 1, hs.den 2, hs.den 3, hs.den 4, hs.den 5, hs.den 6, hs.den 7⟩ rounds
  obtain ⟨a, ha, h⟩ := Result.of_bind h
  obtain ⟨b', hb', h⟩ := Result.of_bind h
  obtain ⟨c, hc, h⟩ := Result.of_bind h
  obtain ⟨d, hd, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  obtain ⟨f, hf, h⟩ := Result.of_bind h
  obtain ⟨g, hg, h⟩ := Result.of_bind h
  obtain ⟨h', hh, h⟩ := Result.of_bind h
  cases h
  rw [compress_eq]
  generalize (List.range' 0 64).foldl (round (schedule block)) _ = x at last ⊢
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => exact add_word ready ha (hs.den 0) last.a
  | 1 => exact add_word ready hb' (hs.den 1) last.b
  | 2 => exact add_word ready hc (hs.den 2) last.c
  | 3 => exact add_word ready hd (hs.den 3) last.d
  | 4 => exact add_word ready he (hs.den 4) last.e
  | 5 => exact add_word ready hf (hs.den 5) last.f
  | 6 => exact add_word ready hg (hs.den 6) last.g
  | 7 => exact add_word ready hh (hs.den 7) last.h
  | i + 8 =>
    rw [getElem!_neg _ _ (by simp)]
    change A.den t (nth (.const 0) i []) = _
    cases i <;> rfl

end BtcLean.Impl.ISA.Symbolic.Sha256
