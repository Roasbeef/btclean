import BtcLean.Script.Pq.Wayscript.Destructive
import Mathlib.Data.List.Perm.Basic

/-!
  # What one Wayscript token can do with a large item

  Give each large value any nonnegative weight and small values weight
  zero. Track occurrences on both stacks, not just set membership. This
  lets the same proof count bytes or isolate a single value. The proof
  follows the interpreter's operations, without a post-step budget check.

  Checked claims:
  * `step_of_pinned` preserves each successful pinned transition.
  * `step_conservation` accounts for both reads and remaining items.
  * `step_no_copy` bounds the multiplicity of each large value separately.
-/

namespace BtcLean.Script.Pq.Wayscript.Destructive

open Interpreter

variable (f : List UInt8 → Nat) {s t : ExecState}

@[local simp] private theorem mass_nil : mass f [] = 0 := rfl

@[local simp] private theorem mass_cons (x : List UInt8) (xs : List (List UInt8)) :
    mass f (x :: xs) = weight f x + mass f xs := rfl

private theorem small {x : List UInt8} (h : x.length ≤ 520) : weight f x = 0 := by
  simp [weight, Nat.not_lt.mpr h]

@[local simp] private theorem bool_small (b : Bool) : weight f (encodeBool b) = 0 :=
  small f (encodeBool_length_le b)

private theorem number_small {n : Int} (h : |n| < 2 ^ 39) :
    weight f (ScriptNum.encode n) = 0 := small f (encode_length_le_520 h)

private theorem mass_split (xs : List (List UInt8)) (n : Nat) :
    mass f (xs.take n) + mass f (xs.drop n) = mass f xs := by
  simp [mass, ← List.sum_append]

private theorem shuffle_mass {op : Opcode} {xs ys : List (List UInt8)}
    (hok : forbidden op xs = false) (h : shuffle op xs = some ys) :
    mass f ys ≤ mass f xs := by
  unfold shuffle at h
  split at h <;> cases h
  all_goals
    try split
  all_goals
    simp [forbidden, large_eq] at hok
    simp only [mass_cons, weight]
    split_ifs <;> omega

private theorem shuffle_live {op : Opcode} (hok : forbidden op s.stack = false)
    (h : applyShuffle op s = .ok t) : live f t ≤ live f s := by
  unfold applyShuffle at h
  split at h
  · rename_i xs hx
    cases h
    exact Nat.add_le_add_right (shuffle_mass f hok hx) _
  · cases h

private theorem pick_live {roll : Bool}
    (hok : forbidden (if roll then .roll else .pick) s.stack = false)
    (h : pickOrRoll roll s = .ok t) : live f t ≤ live f s := by
  unfold pickOrRoll at h
  split at h
  · rename_i x y rest hs
    rw [bind_eq_ok] at h
    obtain ⟨n, hn, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hpos
      split at h
      · cases h
      · rename_i item hi
        cases h
        cases roll
        · have hn' : 0 ≤ n := by omega
          simp [hs, forbidden, hn, hn', large_eq, hi] at hok
          simp only [live, Bool.false_eq_true, ↓reduceIte, hs, mass_cons, small f hok]
          omega
        · obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hi
          have hp : mass f (item :: (y :: rest).eraseIdx n.toNat) = mass f (y :: rest) := by
            rw [← hx]
            exact ((List.getElem_cons_eraseIdx_perm hlt).map (weight f)).sum_eq
          simp only [live, ↓reduceIte, hs, hp]
          rw [mass_cons f x]
          omega
  · cases h

private theorem unary_live {g : Int → Int}
    (hg : ∀ a, |a| < 2 ^ 31 → |g a| < 2 ^ 39)
    (h : unary g s = .ok t) : live f t ≤ live f s := by
  unfold unary at h
  split at h
  · cases h
  · rename_i x xs hs
    rw [bind_eq_ok] at h
    obtain ⟨n, hn, h⟩ := h
    cases h
    simp [live, hs, number_small f (hg n (abs_lt_of_readNumber hn))]

private theorem binary_live {g : Int → Int → Int}
    (hg : ∀ a b, |a| < 2 ^ 31 → |b| < 2 ^ 31 → |g a b| < 2 ^ 39)
    (h : binary g s = .ok t) : live f t ≤ live f s := by
  unfold binary at h
  split at h
  · rename_i y x xs hs
    rw [bind_eq_ok] at h
    obtain ⟨a, ha, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases h
    have hz := number_small f (hg a b (abs_lt_of_readNumber ha) (abs_lt_of_readNumber hb))
    simp only [live, hs, mass_cons, hz]
    omega
  · cases h

private theorem within_live (h : within s = .ok t) : live f t ≤ live f s := by
  unfold within at h
  split at h
  · rename_i _ _ _ _ hs
    iterate 3
      rw [bind_eq_ok] at h
      obtain ⟨_, _, h⟩ := h
    cases h
    simp only [live, hs, mass_cons, bool_small]
    omega
  · cases h

private theorem conditional_live {ctx : Context} {op : Opcode} {on : Bool}
    (h : conditional ctx op on s = .ok t) : live f t ≤ live f s := by
  unfold conditional at h
  split at h
  · split at h
    · split at h
      · cases h
      · rename_i x xs hs
        split at h
        · cases h
        · cases h
          simp [live, hs]
    · cases h; exact le_rfl
  · split at h <;> cases h; exact le_rfl
  · split at h <;> cases h; exact le_rfl
  · cases h
  · cases h; exact le_rfl

private theorem verify_live {err : ScriptError} (h : verifyTop err s = .ok t) :
    mass f (s.stack.take 1) + live f t ≤ live f s := by
  unfold verifyTop at h
  split at h
  · cases h
  · rename_i x xs hs
    split at h
    · cases h; simp [live, hs, Nat.add_assoc]
    · cases h

private theorem equal_live {v : Bool} (h : equal v s = .ok t) :
    mass f (s.stack.take 2) + live f t ≤ live f s := by
  unfold equal at h
  split at h
  · rename_i y x xs hs
    split at h
    · split at h <;> cases h
      simp [live, hs, Nat.add_assoc]
    · cases h
      simp [live, hs, Nat.add_assoc]
  · cases h

private theorem hash_live {g : List UInt8 → List UInt8} (hg : ∀ x, (g x).length ≤ 520)
    (h : hashTop g s = .ok t) : mass f (s.stack.take 1) + live f t ≤ live f s := by
  unfold hashTop at h
  split at h
  · cases h
  · rename_i x xs hs
    cases h
    simp [live, hs, small f (hg x), Nat.add_assoc]

/-- Counting just items over the initial witness limit lets conservation
propagate that limit through moves between the two stacks. -/
def oversized (x : List UInt8) : Nat := if 6000 < x.length then 1 else 0

/-- The limits on every reachable state, including its alternate stack. -/
def Fits (s : ExecState) : Prop :=
  s.stack.length + s.altStack.length ≤ 1000 ∧ live oversized s = 0

private theorem top_length {x : List UInt8} {xs : List (List UInt8)} (hs : Fits s)
    (hx : s.stack = x :: xs) : x.length ≤ 6000 := by
  have h := hs.2
  by_contra! hlarge
  simp [live, hx, weight, oversized, hlarge, show 520 < x.length by omega] at h

private theorem execute_live {ctx : Context} {data : List UInt8} {n : Nat} {op : Opcode}
    (hv : ctx.sigVersion = .tapscript) (hs : Fits s)
    (hnum : ∀ m, op = .pushNumber m → -1 ≤ m ∧ m ≤ 16)
    (hd : data.length ≤ 520) (hok : consumes op = false → forbidden op s.stack = false)
    (hn : ∀ v, op ≠ .checkSig v) (ha : op ≠ .checkSigAdd)
    (h : Interpreter.execute ctx data n op s = .ok t) :
    mass f (s.stack.take (arity op)) + live f t ≤ live f s := by
  have one : |(1 : Int)| < 2 ^ 31 := by norm_num
  cases op <;> simp only [Interpreter.execute] at h <;>
    simp only [arity, List.take_zero, mass_nil, Nat.zero_add]
  case pushData => cases h; simp [live, push, small f hd]
  case pushNumber m =>
    cases h
    obtain ⟨lo, hi⟩ := hnum m rfl
    have hm : |m| < 2 ^ 39 := by rw [abs_lt]; omega
    simp [live, push, number_small f hm]
  case invalid | opReturn | disabled => cases h
  case nop | upgradableNop | codeSeparator => cases h; exact le_rfl
  case checkLockTimeVerify => rw [checkLockTimeVerify_eq h]
  case checkSequenceVerify => rw [checkSequenceVerify_eq h]
  case opIf | verIf | opElse | endIf => exact conditional_live f h
  case verify => exact verify_live f h
  case toAltStack | fromAltStack =>
    split at h
    · cases h
    · rename_i _ _ hx
      cases h
      simp only [live, hx, mass_cons]
      omega
  case twoDrop | twoDup | threeDup | twoOver | twoRot | twoSwap | ifDup | drop | dup | nip
      | over | rot | swap | tuck => exact shuffle_live f (hok rfl) h
  case depth =>
    cases h
    have hc := hs.1
    have hm : |(s.stack.length : Int)| < 2 ^ 39 := by rw [abs_lt]; omega
    simp [push, live, number_small f hm]
  case pick => exact pick_live f (roll := false) (hok rfl) h
  case roll => exact pick_live f (roll := true) (hok rfl) h
  case size =>
    split at h
    · cases h
    · rename_i x xs hx
      cases h
      have hl := top_length hs hx
      have hm : |(x.length : Int)| < 2 ^ 39 := by rw [abs_lt]; omega
      simp [push, live, number_small f hm]
  case equal => exact equal_live f h
  case oneAdd => exact unary_live f (fun n hn => (abs_lt_of_abs_lt_add hn one).1) h
  case oneSub => exact unary_live f (fun n hn => (abs_lt_of_abs_lt_add hn one).2) h
  case negate => exact unary_live f (fun n hn => by rw [abs_neg]; exact hn.trans (by norm_num)) h
  case abs => exact unary_live f (fun n hn => by rw [abs_abs]; exact hn.trans (by norm_num)) h
  case not | zeroNotEqual => exact unary_live f (fun _ _ => abs_boolNumber_lt _) h
  case add => exact binary_live f (fun _ _ ha hb => (abs_lt_of_abs_lt_add ha hb).1) h
  case sub => exact binary_live f (fun _ _ ha hb => (abs_lt_of_abs_lt_add ha hb).2) h
  case boolAnd | boolOr | numNotEqual | lessThan | greaterThan | lessThanOrEqual
      | greaterThanOrEqual =>
    exact binary_live f (fun _ _ _ _ => abs_boolNumber_lt _) h
  case numEqual =>
    rw [bind_eq_ok] at h
    obtain ⟨u, hu, h⟩ := h
    have hu' := binary_live f (fun _ _ _ _ => abs_boolNumber_lt _) hu
    split at h
    · have := verify_live f h
      omega
    · cases h; exact hu'
  case min | max =>
    exact binary_live f (fun a b ha hb => by
      split
      · exact ha.trans (by norm_num)
      · exact hb.trans (by norm_num)) h
  case within => exact within_live f h
  case ripemd160 => exact hash_live f (fun x => by rw [Ripemd160.ripemd160_length]; decide) h
  case sha1 => exact hash_live f (fun x => by rw [Sha1.sha1_length]; decide) h
  case sha256 => exact hash_live f (fun x => by rw [Sha256.sha256_length]; decide) h
  case hash160 => exact hash_live f (fun x => by rw [Hash160.hash160_length]; decide) h
  case hash256 => exact hash_live f (fun x => by rw [Sha256.sha256d_length]; decide) h
  case checkSig v => exact (hn v rfl).elim
  case checkMultiSig => simp [checkMultiSig, hv] at h
  case checkSigAdd => exact (ha rfl).elim

variable {ctx : Context} {tok : Token} {n : Nat}

/-- A token accepted by pinned Wayscript produces exactly the same successor
in the consuming-read experiment, including its remaining signature budget. -/
theorem step_of_pinned (h : Wayscript.step ctx tok n s = .ok t) :
    step ctx tok n s = .ok t := by
  by_cases hc : consumes (Opcode.ofByte tok.opcode) = true
  · simp only [step, hc, ↓reduceIte]
    cases ho : Opcode.ofByte tok.opcode <;> simp [ho, consumes] at hc
    all_goals
      simp only [Wayscript.step, ho] at h
      split_ifs at h <;> first | exact h | cases h
  · simpa [step, hc] using h

private theorem signature_live (hx : s.conditions.all id = true) (hd : tok.data.length ≤ 520)
    (hop : (∃ v, Opcode.ofByte tok.opcode = .checkSig v) ∨ Opcode.ofByte tok.opcode = .checkSigAdd)
    (h : step ctx tok n s = .ok t) :
    t.stack.length + t.altStack.length ≤ 1000 ∧ reads f tok s + live f t ≤ live f s := by
  have hskip : consumes (Opcode.ofByte tok.opcode) = false := by
    rcases hop with ⟨v, hv⟩ | ha <;> simp_all only [consumes]
  simp only [step, hskip, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hc, halt, out, hout, hst⟩ := step_signature_stacks hx hd
    (arity (Opcode.ofByte tok.opcode)) (by
      rcases hop with ⟨v, hv⟩ | ha
      · exact .inl ⟨v, hv, by rw [hv]; rfl⟩
      · exact .inr ⟨ha, by rw [ha]; rfl⟩) h
  have hzero : mass f out = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro x hx'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx'
    exact small f (hout a ha)
  have hadd (xs) : mass f (out ++ xs) = mass f xs := by
    simpa [mass] using congrArg (· + mass f xs) hzero
  refine ⟨hc, ?_⟩
  simp [reads, operands, hx, hd, live, halt, hst, hadd, ← Nat.add_assoc, mass_split]

private theorem ordinary_live (hv : ctx.sigVersion = .tapscript) (hs : Fits s)
    (hx : s.conditions.all id = true) (hd : tok.data.length ≤ 520)
    (hn : ∀ v, Opcode.ofByte tok.opcode ≠ .checkSig v)
    (ha : Opcode.ofByte tok.opcode ≠ .checkSigAdd) (h : step ctx tok n s = .ok t) :
    t.stack.length + t.altStack.length ≤ 1000 ∧ reads f tok s + live f t ≤ live f s := by
  have hpair : Interpreter.step ctx tok n s = .ok t ∧
      (consumes (Opcode.ofByte tok.opcode) = false →
        forbidden (Opcode.ofByte tok.opcode) s.stack = false) := by
    unfold step at h
    split at h
    · exact ⟨h, by simp_all⟩
    · have hsize : ¬ tok.data.length > 520 := by omega
      simp only [Wayscript.step, hx, Bool.not_true, hsize, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i hok
        exact ⟨h, fun _ => Bool.eq_false_iff.mpr hok⟩
  obtain ⟨hstep, hok⟩ := hpair
  refine ⟨step_stackCount_le hstep, ?_⟩
  have he : (Opcode.ofByte tok.opcode).isDisabled = false := by
    by_contra! bad
    simp [Interpreter.step, dispatch, countOpcode, hv, SigVersion.isPreTapscript,
      Nat.not_lt.mpr hd, bad, bind, Except.bind] at hstep
  rw [step_tapscript_exec hv hx hd he, bind_eq_ok] at hstep
  obtain ⟨u, hu, ht⟩ := hstep
  obtain ⟨rfl, _⟩ := checkStackSize_eq_ok ht
  simp only [reads, operands, hx, hd, decide_true, Bool.and_self, ↓reduceIte]
  exact execute_live f (t := u) hv hs (fun _ hm => Opcode.ofByte_eq_pushNumber hm) hd hok hn ha hu

private theorem step_live (hv : ctx.sigVersion = .tapscript) (hs : Fits s)
    (h : step ctx tok n s = .ok t) :
    t.stack.length + t.altStack.length ≤ 1000 ∧ reads f tok s + live f t ≤ live f s := by
  by_cases hd : tok.data.length ≤ 520
  · cases hx : s.conditions.all id with
    | false =>
      have hstep : Interpreter.step ctx tok n s = .ok t := by
        simpa [step, Wayscript.step, hx] using h
      refine ⟨step_stackCount_le hstep, ?_⟩
      simp only [reads, operands, hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mass_nil,
        Nat.zero_add]
      rw [Interpreter.step, bind_eq_ok] at hstep
      obtain ⟨u, hu, ht⟩ := hstep
      obtain ⟨rfl, _⟩ := checkStackSize_eq_ok ht
      simp only [dispatch, Nat.not_lt.mpr hd, ↓reduceIte, countOpcode, hv,
        SigVersion.isPreTapscript, Bool.false_and, Bool.false_eq_true, bind, Except.bind, hx] at hu
      split at hu
      · cases hu
      · split at hu
        · exact conditional_live f (t := u) hu
        · cases hu; exact le_rfl
    | true =>
      by_cases hop : (∃ v, Opcode.ofByte tok.opcode = .checkSig v) ∨
          Opcode.ofByte tok.opcode = .checkSigAdd
      · exact signature_live f hx hd hop h
      · push Not at hop
        exact ordinary_live f hv hs hx hd hop.1 hop.2 h
  · have hlarge : tok.data.length > 520 := by omega
    simp [step, Wayscript.step, Interpreter.step, dispatch, hlarge, bind, Except.bind] at h

/-- Every successful step preserves the size limits. For any weight on large
values, the weight read plus the weight left on both stacks is at most the
weight available before the step. -/
theorem step_conservation (hv : ctx.sigVersion = .tapscript) (hs : Fits s)
    (h : step ctx tok n s = .ok t) :
    Fits t ∧ reads f tok s + live f t ≤ live f s := by
  obtain ⟨hc, hw⟩ := step_live f hv hs h
  have hb := (step_live oversized hv hs h).2
  have hz := hs.2
  exact ⟨⟨hc, by omega⟩, hw⟩

/-- The number of occurrences of any given large value across both stacks
cannot increase, even if several witness arguments have identical bytes. -/
theorem step_no_copy {x : List UInt8} (hx : 520 < x.length)
    (hv : ctx.sigVersion = .tapscript) (hs : Fits s) (h : step ctx tok n s = .ok t) :
    (t.stack ++ t.altStack).count x ≤ (s.stack ++ s.altStack).count x := by
  let indicator := fun y : List UInt8 => if y = x then 1 else 0
  have hc (xs : List (List UInt8)) : mass indicator xs = xs.count x := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      by_cases hy : y = x
      · simp [hy, ih, weight, hx, indicator, Nat.add_comm]
      · simp [ih, weight, indicator, hy]
  have hw := (step_conservation indicator hv hs h).2
  simp only [live, hc] at hw
  rw [List.count_append, List.count_append]
  omega

end BtcLean.Script.Pq.Wayscript.Destructive
