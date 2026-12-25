import BtcLean.Impl.ISA.RV64.CoreLaxSequence

/-!
  # The first integer header in the lax DER parser on RV64

  The parser skips leading zeros of a long length and folds at most three
  significant bytes.

  Checked claims:
  * The parser stops where the reference rule for the header does.
  * On success it knows the position and the length of the integer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open X86 (Counts.value Counts.signed Counts.add Counts.same)
open X86.Eval.Strict (octet small)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {data : Word} {body : List UInt8}
  {q c d v : Nat}

/-- The registers that hold results of earlier steps. -/
private def Hold (r u : Nat → Word) : Prop :=
  LaxKept r u ∧ ∀ j ∈ [8, 22, 23], u j = r j

private theorem Hold.trans {u w : Nat → Word} (h : Hold r u) (k : Hold u w) : Hold r w :=
  ⟨h.1.trans k.1, fun j mem => (k.2 j mem).trans (h.2 j mem)⟩

/-- Leading zeros of a long length are skipped. -/
private theorem zeros (linked : Linked p m) (bytes : SigBytes p m data body)
    (bound : body.length < 2 ^ 31) (src : r 9 = data) (pos : r 15 = word q) (count : r 14 = word c)
    (fit : q + c ≤ body.length) :
    CheckedArrives p ⟨laxRule + 426, r, m⟩ (fun t => ∃ z ≤ c,
      digitsAt body q c = (body.drop (q + z)).take (c - z) ∧ t.regs 15 = word (q + z) ∧
      Hold r t.regs ∧ t.mem = m ∧ (z = c ∧ t.pc = laxRule + 522 ∨
        z < c ∧ t.pc = laxRule + 444 ∧ t.regs 14 = word (c - z) ∧
          t.regs 13 = data + word (q + z))) := by
  have linked0 := linked
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  induction c generalizing q r with
  | zero =>
    rv_steps 1 linked ex linked [count, show (word 0 == 0#64) = true from by decide] 522
    exact ⟨_, .refl, 0, le_rfl, by simp [digitsAt], pos, by simp [Hold, LaxKept], rfl,
      .inl ⟨rfl, rfl⟩⟩
  | succ c ih =>
    have some : (word (c + 1) == 0#64) = false := by
      rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
      simp
    obtain ⟨a0, b0⟩ := bytes q (by omega)
    have x0 := small body q
    have test : (word (octet body q) != 0#64) = !decide (octet body q = 0) := by
      rw [bne, show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
    by_cases zero : octet body q = 0
    · rw [decide_eq_true zero] at test
      have less : word (c + 1) + 18446744073709551615#64 = word c := less_word (k := 1) (by omega)
      have more : word q + 1#64 = word (q + 1) := Counts.add q 1
      suffices CheckedArrives p ⟨laxRule + 426, r, m⟩ (fun t => t.pc = laxRule + 426 ∧
          t.regs 15 = word (q + 1) ∧ t.regs 14 = word c ∧ Hold r t.regs ∧ t.mem = m) by
        obtain ⟨t, path, pc, pos1, count1, hold, mem⟩ := this
        obtain ⟨pc0, r1, m1⟩ := t
        dsimp only at *
        subst pc mem
        obtain ⟨w, path2, z, le, eq, pos2, hold2, mem, rest⟩ := ih
          ((hold.1 9 (by simp)).trans src) pos1 count1 (by omega)
        refine ⟨w, path.trans path2, z + 1, by omega, ?_, ?_, hold.trans hold2, mem, ?_⟩
        · rw [digits_zero (by omega) zero, eq, show q + 1 + z = q + (z + 1) by omega,
            show c + 1 - (z + 1) = c - z by omega]
        · rw [pos2, show q + 1 + z = q + (z + 1) by omega]
        · rw [show c + 1 - (z + 1) = c - z by omega, show q + (z + 1) = q + 1 + z by omega]
          rcases rest with ⟨eq, pc⟩ | ⟨lt, more⟩
          · exact .inl ⟨by omega, pc⟩
          · exact .inr ⟨by omega, more⟩
      rv_steps 3 linked ex linked [count, some, src, pos, b0, test, less, more] 426
      exact ⟨_, .refl, rfl, rfl, rfl, by simp [Hold, LaxKept, put_apply], rfl⟩
    · rw [decide_eq_false zero] at test
      rv_steps 2 linked ex linked [count, some, src, pos, b0, test] 444
      refine ⟨_, .refl, 0, by omega, digits_some (by omega) zero, pos,
        by simp [Hold, LaxKept, put_apply], rfl, .inr ⟨by omega, rfl, count, rfl⟩⟩

/-- The significant bytes are folded. -/
private theorem fold (linked : Linked p m) (bytes : SigBytes p m data body)
    (bound : body.length < 2 ^ 31) (src : r 9 = data) (pos : r 15 = word q) (count : r 14 = word d)
    (ptr : r 13 = data + word q) (some : 0 < d) (fit : q + d ≤ body.length) :
    CheckedArrives p ⟨laxRule + 444, r, m⟩ (fun t => t.mem = m ∧ Hold r t.regs ∧
      if d < 4 then t.pc = laxRule + 208 ∧ t.regs 15 = word (q + d) ∧
        t.regs 12 = word (natOfBytes ((body.drop q).take d))
      else t.pc = laxRule + 98 ∧ t.regs 10 = 0) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  have value := Counts.value (n := d) (by omega)
  have sum := Counts.add q d
  by_cases few : d < 4
  case neg =>
    rv_steps 1 linked ex linked [count, value, show 3 < d by omega] 98
    exact ⟨_, .refl, rfl, by simp [Hold, LaxKept, put_apply], by
      rw [ite_eq_right few]; exact ⟨rfl, rfl⟩⟩
  have three : ¬ 3 < d := by omega
  have next (i : Nat) : data + (word i + 1#64) = data + word (i + 1) := by
    rw [show (1#64 : Word) = word 1 from rfl, Counts.add]
  have shift {n : Nat} (lt : n < 2 ^ 48) : word n <<< 8 = word (n * 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Counts.value (by omega), Counts.value (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have none : (0#64 : Word) <<< 8 = 0#64 := by decide
  have places (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
      (data + word i != data + word j) = !decide (i = j) := by
    rw [bne, same_place data hi hj]
  obtain ⟨a0, b0⟩ := bytes q (by omega)
  have x0 := small body q
  obtain ⟨c0, h0, d0⟩ := drop_octet (body := body) (q := q) (by omega)
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · have t1 := places (q + 1) (q + 1) (by omega) (by omega)
    simp only [decide_true, Bool.not_true] at t1
    rv_steps 3 linked ex linked [count, value, three, src, pos, ptr, sum, none, b0, next, t1] 208
    refine ⟨_, .refl, rfl, by simp [Hold, LaxKept, put_apply], ?_⟩
    rw [d0, List.take_succ_cons, List.take_zero]
    exact ⟨rfl, rfl, by simp [natOfBytes, h0, put_apply]⟩
  · obtain ⟨a1, b1⟩ := bytes (q + 1) (by omega)
    have x1 := small body (q + 1)
    obtain ⟨c1, h1, d1⟩ := drop_octet (body := body) (q := q + 1) (by omega)
    have t1 := places (q + 1) (q + 2) (by omega) (by omega)
    have t2 := places (q + 2) (q + 2) (by omega) (by omega)
    rw [decide_eq_false (by omega)] at t1
    simp only [decide_true, Bool.not_true, Bool.not_false] at t1 t2
    rv_steps 4 linked ex linked [count, value, three, src, pos, ptr, sum, none, b0, next, t1, b1,
      Nat.add_assoc, shift (n := octet body q) (by omega), t2,
      Counts.add (octet body q * 256)] 208
    refine ⟨_, .refl, rfl, by simp [Hold, LaxKept, put_apply], ?_⟩
    rw [d0, List.take_succ_cons, d1, List.take_succ_cons, List.take_zero]
    exact ⟨rfl, rfl, by simp [natOfBytes, h0, h1, put_apply]⟩
  · obtain ⟨a1, b1⟩ := bytes (q + 1) (by omega)
    obtain ⟨a2, b2⟩ := bytes (q + 2) (by omega)
    have x1 := small body (q + 1)
    have x2 := small body (q + 2)
    obtain ⟨c1, h1, d1⟩ := drop_octet (body := body) (q := q + 1) (by omega)
    obtain ⟨c2, h2, d2⟩ := drop_octet (body := body) (q := q + 2) (by omega)
    have t1 := places (q + 1) (q + 3) (by omega) (by omega)
    have t2 := places (q + 2) (q + 3) (by omega) (by omega)
    have t3 := places (q + 3) (q + 3) (by omega) (by omega)
    rw [decide_eq_false (by omega)] at t1 t2
    simp only [decide_true, Bool.not_true, Bool.not_false] at t1 t2 t3
    rv_steps 5 linked ex linked [count, value, three, src, pos, ptr, sum, none, b0, next, t1, b1,
      Nat.add_assoc, shift (n := octet body q) (by omega), t2, b2,
      shift (n := octet body q * 256 + octet body (q + 1)) (by omega), t3,
      Counts.add (octet body q * 256),
      Counts.add ((octet body q * 256 + octet body (q + 1)) * 256)] 208
    refine ⟨_, .refl, rfl, by simp [Hold, LaxKept, put_apply], ?_⟩
    rw [d0, List.take_succ_cons, d1, List.take_succ_cons, d2,
      List.take_succ_cons, List.take_zero]
    exact ⟨rfl, rfl, by simp [natOfBytes, h0, h1, h2, put_apply]⟩

/-- What is known behind the header. -/
private def Found (r : Nat → Word) (m : Memory) (body : List UInt8) (s n : Nat) (t : State) :
    Prop :=
  t.pc = laxRule + 222 ∧ t.regs 15 = word s ∧ t.regs 12 = word n ∧
    t.regs 22 = word (s + n) ∧ t.regs 8 = word body.length ∧ LaxKept r t.regs ∧ t.mem = m

/-- The content has to fit. -/
private theorem check {s n : Nat} (linked : Linked p m) (bound : body.length < 2 ^ 31)
    (total : r 8 = word body.length) (pos : r 15 = word s) (count : r 12 = word n)
    (fit : s ≤ body.length) (few : n < 2 ^ 31) :
    CheckedArrives p ⟨laxRule + 208, r, m⟩ (fun t =>
      if n ≤ body.length - s then Found r m body s n t else LaxBad r m t) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  have less := less_word fit
  have value := Counts.value (n := body.length - s) (by omega)
  have value2 := Counts.value (n := n) (by omega)
  have sum := Counts.add n s
  by_cases ok : n ≤ body.length - s
  · rv_steps 2 linked ex linked [total, pos, count, less, value, value2, ok, sum,
      Nat.not_lt.mpr ok] 222
    refine ⟨_, .refl, ?_⟩
    simp [Found, LaxKept, put_apply, pos, count, total, Nat.add_comm n s]
  · rv_steps 1 linked ex linked [total, pos, count, less, value, value2, ok,
      Nat.lt_of_not_le ok] 98
    refine ⟨_, .refl, ?_⟩
    simp [LaxBad, LaxKept, put_apply]

/-- The header is read from its tag on. -/
theorem laxFirst (linked : Linked p m) (bytes : SigBytes p m data body)
    (bound : body.length < 2 ^ 31) (total : r 8 = word body.length) (src : r 9 = data)
    (pos : r 15 = word q) (fit : q ≤ body.length) :
    CheckedArrives p ⟨laxRule + 158, r, m⟩ (fun t =>
      (Der.readInteger (body.drop q) = none ∧ LaxBad r m t) ∨
      ∃ s n, s + n ≤ body.length ∧ Der.readInteger (body.drop q) =
        some ((body.drop s).take n, body.drop (s + n)) ∧ t.pc = laxRule + 222 ∧
        t.regs 15 = word s ∧ t.regs 12 = word n ∧ t.regs 22 = word (s + n) ∧
          t.regs 8 = word body.length ∧ LaxKept r t.regs ∧ t.mem = m) := by
  have linked0 := linked
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  -- the content test after either form of the length
  have finish {t : State} {s n : Nat} (path : CheckedTrace p ⟨laxRule + 158, r, m⟩ t)
      (pc : t.pc = laxRule + 208) (mem : t.mem = m) (hold : Hold r t.regs)
      (pos : t.regs 15 = word s) (count : t.regs 12 = word n) (fit : s ≤ body.length)
      (few : n < 2 ^ 31) (rule : Der.readInteger (body.drop q) =
        if n ≤ body.length - s then some ((body.drop s).take n, body.drop (s + n)) else none) :
      CheckedArrives p ⟨laxRule + 158, r, m⟩ (fun t =>
      (Der.readInteger (body.drop q) = none ∧ LaxBad r m t) ∨
      ∃ s n, s + n ≤ body.length ∧ Der.readInteger (body.drop q) =
        some ((body.drop s).take n, body.drop (s + n)) ∧ t.pc = laxRule + 222 ∧
        t.regs 15 = word s ∧ t.regs 12 = word n ∧ t.regs 22 = word (s + n) ∧
          t.regs 8 = word body.length ∧ LaxKept r t.regs ∧ t.mem = m) := by
    obtain ⟨pc0, r1, m1⟩ := t
    dsimp only at *
    subst pc mem
    obtain ⟨w, path2, state⟩ := check linked0 bound ((hold.2 8 (by simp)).trans total) pos count
      fit few
    refine ⟨w, path.trans path2, ?_⟩
    split at state
    · rename_i ok
      obtain ⟨pc, a, b, c, e, kept, mem⟩ := state
      refine .inr ⟨s, n, by omega, by rw [rule, ite_eq_left ok], pc, a, b, c, e,
        hold.1.trans kept, mem⟩
    · rename_i bad
      obtain ⟨pc, zero, kept, mem⟩ := state
      exact .inl ⟨by rw [rule, ite_eq_right bad], pc, zero, hold.1.trans kept, mem⟩
  have ends (n : Nat) (le : n ≤ body.length) :
      (word body.length == word n) = decide (body.length = n) :=
    Counts.same (by omega) (by omega)
  have end0 := ends q fit
  have end0' : (word q == word body.length) = decide (body.length = q) := by
    rw [BEq.comm, end0]
  by_cases last : body.length = q
  · rw [decide_eq_true last] at end0 end0'
    rv_steps 1 linked ex linked [total, src, pos, end0, end0'] 98
    exact ⟨_, .refl, .inl ⟨integer_bad (.inl (by omega)), rfl, rfl,
      by simp [LaxKept, put_apply], rfl⟩⟩
  rw [decide_eq_false last] at end0 end0'
  obtain ⟨a0, b0⟩ := bytes q (by omega)
  have x0 := small body q
  have tag : (word (octet body q) != 2#64) = !decide (octet body q = 2) := by
    rw [bne, show (2#64 : Word) = word 2 from rfl, Counts.same (by omega) (by decide)]
  by_cases good : octet body q = 2
  case neg =>
    rw [decide_eq_false good] at tag
    rv_steps 2 linked ex linked [total, src, pos, end0, end0', b0, tag] 98
    exact ⟨_, .refl, .inl ⟨integer_bad (.inr good), rfl, rfl,
      by simp [LaxKept, put_apply], rfl⟩⟩
  rw [decide_eq_true good] at tag
  have one : word q + 1#64 = word (q + 1) := Counts.add q 1
  have two : word q + 2#64 = word (q + 2) := Counts.add q 2
  have end1 := ends (q + 1) (by omega)
  by_cases single : body.length = q + 1
  · rw [decide_eq_true single] at end1
    rv_steps 3 linked ex linked [total, src, pos, end0, end0', b0, tag, one, end1] 98
    exact ⟨_, .refl, .inl ⟨integer_bad (.inl (by omega)), rfl, rfl,
      by simp [LaxKept, put_apply], rfl⟩⟩
  rw [decide_eq_false single] at end1
  obtain ⟨a1, b1⟩ := bytes (q + 1) (by omega)
  have x1 := small body (q + 1)
  have sign := signTest x1
  have flip : word (q + 1) + data = data + word (q + 1) := BitVec.add_comm _ _
  by_cases short : octet body (q + 1) < 128
  · rw [decide_eq_true short] at sign
    suffices CheckedArrives p ⟨laxRule + 158, r, m⟩ (fun t => t.pc = laxRule + 208 ∧
        t.mem = m ∧ Hold r t.regs ∧ t.regs 15 = word (q + 2) ∧
        t.regs 12 = word (octet body (q + 1))) by
      obtain ⟨t, path, pc, mem, hold, pos, count⟩ := this
      exact finish path pc mem hold pos count (by omega) (by omega)
        (integer_short (by omega) good short)
    rv_steps 4 linked ex linked [total, src, pos, end0, end0', b0, tag, one, two, end1, flip, b1,
      sign] 208
    exact ⟨_, .refl, rfl, rfl, by simp [Hold, LaxKept, put_apply], rfl, rfl⟩
  rw [decide_eq_false short] at sign
  obtain ⟨c, count⟩ : ∃ c, octet body (q + 1) = 128 + c := ⟨octet body (q + 1) - 128, by omega⟩
  have rule := integer_long (by omega) good count
  have high : word (octet body (q + 1)) + 18446744073709551488#64 = word c := by
    have := less_word (n := 128 + c) (k := 128) (by omega)
    rwa [Nat.add_sub_cancel_left, ← count] at this
  have less := less_word (n := body.length) (k := q + 2) (by omega)
  have value1 := Counts.value (n := body.length - (q + 2)) (by omega)
  have value2 := Counts.value (n := c) (by omega)
  by_cases room : c ≤ body.length - (q + 2)
  case neg =>
    rv_steps 5 linked ex linked [total, src, pos, end0, end0', b0, tag, one, two, end1, flip, b1,
      sign, high, less, value1, value2, Nat.lt_of_not_le room] 98
    exact ⟨_, .refl, .inl ⟨by rw [rule, ite_eq_right fun h => room h.1], rfl, rfl,
      by simp [LaxKept, put_apply], rfl⟩⟩
  have enter : CheckedArrives p ⟨laxRule + 158, r, m⟩ (fun t => t.pc = laxRule + 426 ∧
      t.mem = m ∧ Hold r t.regs ∧ t.regs 15 = word (q + 2) ∧ t.regs 14 = word c) := by
    rv_steps 5 linked ex linked [total, src, pos, end0, end0', b0, tag, one, two, end1, flip, b1,
      sign, high, less, value1, value2, Nat.not_lt.mpr room] 426
    exact ⟨_, .refl, rfl, rfl, by simp [Hold, LaxKept, put_apply], rfl, rfl⟩
  obtain ⟨t, path, pc, mem, hold, pos1, count1⟩ := enter
  obtain ⟨pc0, r1, m1⟩ := t
  dsimp only at *
  subst pc mem
  obtain ⟨t2, path2, z, le, digits, pos2, hold2, mem, rest⟩ := zeros linked0 bytes bound
    ((hold.1 9 (by simp)).trans src) pos1 count1 (by omega)
  have hold2 := hold.trans hold2
  have path2 := path.trans path2
  obtain ⟨pc0, r2, m2⟩ := t2
  dsimp only at *
  subst mem
  rcases rest with ⟨rfl, pc⟩ | ⟨lt, pc, count2, ptr⟩
  · subst pc
    have empty : digitsAt body (q + 2) z = [] := by rw [digits, Nat.sub_self]; rfl
    have at_ : (0#64 : Word) = word 0 := rfl
    suffices CheckedArrives p ⟨laxRule + 522, r2, m2⟩ (fun t => t.pc = laxRule + 222 ∧
        t.regs 15 = word (q + 2 + z) ∧ t.regs 12 = word 0 ∧ t.regs 22 = word (q + 2 + z + 0) ∧
          t.regs 8 = word body.length ∧
        LaxKept r2 t.regs ∧ t.mem = m2) by
      obtain ⟨t3, path3, pc, a, b, c, e, kept, mem⟩ := this
      refine ⟨t3, path2.trans path3, .inr ⟨q + 2 + z, 0, by omega, ?_, pc, a, b, c, e,
        hold2.1.trans kept, mem⟩⟩
      rw [rule, empty, ite_eq_left ⟨room, by simp, by simp [natOfBytes]⟩]
      rfl
    rv_steps 1 linked ex linked [pos2] 222
    exact ⟨_, .refl, rfl, by simp [put_apply, pos2], rfl, rfl, by simp [put_apply,
      (hold2.2 8 (by simp)).trans total],
      by simp [LaxKept, put_apply], rfl⟩
  · subst pc
    have size : (digitsAt body (q + 2) c).length = c - z := by
      rw [digits, List.length_take, List.length_drop]
      omega
    obtain ⟨t3, path3, mem, hold3, state⟩ := fold linked0 bytes bound
      ((hold2.1 9 (by simp)).trans src) pos2 count2 ptr (by omega) (by omega)
    have hold3 := hold2.trans hold3
    have path3 := path2.trans path3
    split at state
    · rename_i few
      obtain ⟨pc, pos3, count3⟩ := state
      rw [show q + 2 + z + (c - z) = q + 2 + c by omega] at pos3
      rw [← digits] at count3
      refine finish path3 pc mem hold3 pos3 count3 (by omega) ?_ ?_
      · have := natOfBytes_lt (digitsAt body (q + 2) c)
        have : 256 ^ (digitsAt body (q + 2) c).length ≤ 256 ^ 3 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · rw [rule]
        simp only [room, show (digitsAt body (q + 2) c).length < 4 by omega, true_and]
    · rename_i many
      exact ⟨t3, path3, .inl ⟨by rw [rule, ite_eq_right fun h => many (by omega)], state.1,
        state.2, hold3.1, mem⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
