import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # The copy loop of the Go compiler on RV64

  The Go compiler copies a hash of 32 bytes with a loop. Each round moves
  eight bytes one by one. The loops differ only in their registers. One
  theorem covers all of them.

  Checked claims:
  * `leads_copyLoop`: the loop copies the range and changes nothing else.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State put put_apply reg storeLE readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `n` pairs of a load through register `a` and a store through register
`b`. The byte moves through register `t`. -/
def copyBytes (a b t : Nat) : Nat → Nat → Stretch → Stretch
  | _, 0, tail => tail
  | i, n + 1, tail => .next (.base (.lb t a (BitVec.ofNat 64 i))) 4
      (.next (.base (.sb b t (BitVec.ofNat 64 i))) 4 (copyBytes a b t (i + 1) n tail))

/-- One round of the loop. Register `e` has the end of the source. -/
def copyRound (a b e t : Nat) : Stretch :=
  copyBytes a b t 0 8 (.next (.base (.addi a a 8#64)) 2 (.next (.base (.addi b b 8#64)) 2
    (.last (.base (.bne e a 18446744073709551548#64)) 4)))

variable {p : Permissions} {lib : Library} {post rest : State → Prop} {a b e t : Nat}
  {r r' : Nat → Word} {m : Memory} {pc src dst : Word}

/-- The registers are the same except for `t`. -/
private def But (t : Nat) (r r' : Nat → Word) : Prop := ∀ j, j ≠ t → r' j = r j

private theorem byte_store (m : Memory) (x v y : Word) :
    storeLE 1 m x v y = if y = x then v.setWidth 8 else m y := by
  have at_ : (y - x).toNat < 1 ↔ y = x := by
    constructor
    · intro h
      have := x.isLt
      have := y.isLt
      rw [BitVec.toNat_sub] at h
      exact BitVec.eq_of_toNat_eq (by omega)
    · rintro rfl
      simp
  simp only [storeLE, at_]
  split_ifs with h
  · subst h
    simp
  · rfl

private theorem narrow_byte (x : BitVec 8) : (x.signExtend 64).setWidth 8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, lt, decide_true, Bool.true_and,
    ite_true, show i < 64 by omega]

private theorem owes_bytes {tail : Stretch} (at_ : t ≠ a) (bt : t ≠ b) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (t0 : t ≠ 0) (n i : Nat) (read : ∀ j < i + n, p.readable (r a + BitVec.ofNat 64 j))
    (write : ∀ j < i + n, p.writable (r b + BitVec.ofNat 64 j))
    (apart : ∀ j < i + n, ∀ k < i + n, r a + BitVec.ofNat 64 j ≠ r b + BitVec.ofNat 64 k)
    (diff : ∀ j < i + n, ∀ k < i + n, j ≠ k → r b + BitVec.ofNat 64 j ≠ r b + BitVec.ofNat 64 k)
    (same : But t r r') {heap : Memory}
    (done : ∀ j < i, heap (r b + BitVec.ofNat 64 j) = m (r a + BitVec.ofNat 64 j))
    (other : ∀ x, (∀ j < i, x ≠ r b + BitVec.ofNat 64 j) → heap x = m x)
    (next : ∀ q out, But t r q →
      (∀ j < i + n, out (r b + BitVec.ofNat 64 j) = m (r a + BitVec.ofNat 64 j)) →
      (∀ x, (∀ j < i + n, x ≠ r b + BitVec.ofNat 64 j) → out x = m x) →
      tail.owes p rest ⟨pc + BitVec.ofNat 64 (8 * n), q, out⟩) :
    (copyBytes a b t i n tail).owes p rest ⟨pc, r', heap⟩ := by
  induction n generalizing i r' heap pc with
  | zero => simpa [copyBytes] using next r' heap same done other
  | succ n ih =>
    have ra : reg r' a = r a := by rw [reg, ite_eq_right a0, same a at_.symm]
    have rb (v : Word) : reg (put r' t v) b = r b := by
      rw [reg, ite_eq_right b0, put_apply, ite_eq_right t0, ite_eq_right bt.symm, same b bt.symm]
    have rt (v : Word) : reg (put r' t v) t = v := by
      rw [reg, ite_eq_right t0, put_apply, ite_eq_right t0, ite_eq_left rfl]
    have one (permit : Word → Prop) (x : Word) (h : permit x) : DataAccess permit x 1 :=
      ⟨Nat.mod_one _, by have := x.isLt; omega, fun i lt => by
        obtain rfl : i = 0 := by omega
        simpa using h⟩
    refine ⟨one _ _ (by rw [ra]; exact read i (by omega)), one _ _ ?_, ?_⟩
    · change p.writable (reg (put r' t _) b + _)
      rw [rb]
      exact write i (by omega)
    · change (copyBytes a b t (i + 1) n tail).owes p rest
        ⟨pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 4, put r' t _, storeLE 1 heap
          (reg (put r' t _) b + _) (reg (put r' t _) t)⟩
      rw [rb, rt, ra]
      refine ih (i + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc])
        (by rwa [Nat.add_right_comm, Nat.add_assoc]) (by rwa [Nat.add_right_comm, Nat.add_assoc])
        (by rwa [Nat.add_right_comm, Nat.add_assoc]) ?_ ?_ ?_ ?_
      · intro j ne
        rw [put_apply, ite_eq_right t0, ite_eq_right ne, same j ne]
      · intro j lt
        rw [byte_store]
        by_cases eq : j = i
        · subst eq
          rw [ite_eq_left rfl, ← other _ fun k lt => apart j (by omega) k (by omega)]
          exact narrow_byte _
        · rw [ite_eq_right (diff j (by omega) i (by omega) eq)]
          exact done j (by omega)
      · intro x off
        rw [byte_store, ite_eq_right (off i (by omega))]
        exact other x fun j lt => off j (by omega)
      · intro q out keep all others
        have := next q out keep (by rwa [Nat.add_right_comm, Nat.add_assoc] at all)
          (by rwa [Nat.add_right_comm, Nat.add_assoc] at others)
        rwa [show pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 (8 * n) =
          pc + BitVec.ofNat 64 (8 * (n + 1)) by
            rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
            congr 2; omega]

private theorem range_ne (x : Word) {j k n : Nat} (small : n ≤ 2 ^ 64) (hj : j < n) (hk : k < n)
    (ne : j ≠ k) : x + BitVec.ofNat 64 j ≠ x + BitVec.ofNat 64 k := by
  intro eq
  have same := congrArg BitVec.toNat eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at same
  omega

private theorem owes_round (at_ : t ≠ a) (bt : t ≠ b) (et : t ≠ e) (ab : a ≠ b) (ea : e ≠ a)
    (eb : e ≠ b) (a0 : a ≠ 0) (b0 : b ≠ 0) (t0 : t ≠ 0) (e0 : e ≠ 0) {q : Nat → Word}
    (read : Span p.readable (r a) 8) (write : Span p.writable (r b) 8)
    (apart : Apart (r a, 8) (r b, 8)) (same : But t r q)
    (next : ∀ v out, Copy m out (r b) (r a) 8 → Changes [(r b, 8)] m out →
      rest ⟨if r e = r a + 8#64 then pc + 72#64 else pc,
        put (put (put r a (r a + 8#64)) b (r b + 8#64)) t v, out⟩) :
    (copyRound a b e t).owes p rest ⟨pc, q, m⟩ := by
  refine owes_bytes at_ bt a0 b0 t0 8 0 read.2 write.2 ?_
    (fun j hj k hk ne => range_ne _ (by omega) hj hk ne) same
    (fun j no => absurd no (Nat.not_lt_zero j)) (fun _ _ => rfl) fun u out keep all others => ?_
  · intro j hj k hk eq
    exact apart _ (hits_offset hj) (by rw [Tokenizer.word, eq]; exact hits_offset hk)
  have ua : reg u a = r a := by rw [reg, ite_eq_right a0, keep a at_.symm]
  have file : put (put u a (r a + 8#64)) b (r b + 8#64) =
      put (put (put r a (r a + 8#64)) b (r b + 8#64)) t (u t) := by
    funext j
    simp only [put_apply]
    by_cases jt : j = t
    · subst jt
      simp [t0, bt, at_]
    · simp [jt, keep j jt]
  have ub : reg (put u a (r a + 8#64)) b = r b := by
    rw [reg, ite_eq_right b0, put_apply, ite_eq_right a0, ite_eq_right ab.symm, keep b bt.symm]
  have ve : reg (put (put u a (r a + 8#64)) b (r b + 8#64)) e = r e := by
    simp [reg, put_apply, e0, ea, eb, keep e et.symm]
  have va : reg (put (put u a (r a + 8#64)) b (r b + 8#64)) a = r a + 8#64 := by
    simp [reg, put_apply, a0, ab]
  have := next (u t) out all fun x off => others x fun j lt eq => by
    have := off _ (List.mem_singleton.mpr rfl)
    have hit := hits_offset (a := r b) lt
    rw [Tokenizer.word, ← eq] at hit
    exact absurd hit (not_lt.mpr this)
  refine ⟨trivial, trivial, trivial, ?_⟩
  change rest ⟨if reg (put (put u a (reg u a + 8#64)) b (reg (put u a (reg u a + 8#64)) b + 8#64)) e
      != reg (put (put u a (reg u a + 8#64)) b (reg (put u a (reg u a + 8#64)) b + 8#64)) a then _
    else _, put (put u a (reg u a + 8#64)) b (reg (put u a (reg u a + 8#64)) b + 8#64), out⟩
  rw [ua, ub, ve, va, file]
  convert this using 2
  by_cases h : r e = r a + 8#64
  · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    change pc + _ + _ + _ + _ = _
    simp only [BitVec.add_assoc]
    rfl
  · have : (r e != r a + 8#64) = true := by simpa using h
    rw [ite_eq_left this, ite_eq_right h]
    change pc + _ + _ + _ + _ = _
    simp only [BitVec.add_assoc]
    exact BitVec.add_zero pc

private theorem one_round {i : CodeImage} (code : Loaded p i m) (off fuel : Nat)
    (decoded : stretch i.bytes [] off fuel = some (copyRound a b e t))
    (even : Nat.beq (off % 2) 0 = true)
    (names : (t ≠ a ∧ t ≠ b ∧ t ≠ e ∧ a ≠ b ∧ e ≠ a ∧ e ≠ b) ∧ a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0 ∧ e ≠ 0)
    {j n : Nat} (small : n < 2 ^ 64) (fit : 8 * j + 8 ≤ n)
    (at_a : r a = src + BitVec.ofNat 64 (8 * j)) (at_b : r b = dst + BitVec.ofNat 64 (8 * j))
    (at_e : r e = src + BitVec.ofNat 64 n)
    (read : Span p.readable src n) (write : Span p.writable dst n)
    (apart : Apart (src, n) (dst, n)) {start : Memory}
    (copy : Copy start m dst src (8 * j)) (changes : Changes [(dst, n)] start m)
    (frozen : Frozen p start m)
    (next : ∀ v out, Copy start out dst src (8 * (j + 1)) → Changes [(dst, n)] start out →
      Frozen p start out → Frozen p m out → Leads p lib
        ⟨if 8 * (j + 1) = n then i.base + BitVec.ofNat 64 off + 72#64
            else i.base + BitVec.ofNat 64 off,
          put (put (put r a (src + BitVec.ofNat 64 (8 * (j + 1)))) b
            (dst + BitVec.ofNat 64 (8 * (j + 1)))) t v, out⟩ post) :
    Leads p lib ⟨i.base + BitVec.ofNat 64 off, r, m⟩ post := by
  obtain ⟨⟨ta, tb, te, ab, ea, eb⟩, a0, b0, t0, e0⟩ := names
  have step (x : Word) : x + BitVec.ofNat 64 (8 * j) + 8#64 =
      x + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have part (x : Word) : Part (x + BitVec.ofNat 64 (8 * j), 8) (x, n) :=
    Part.at_ (s := (x, n)) _ _ (by rw [BitVec.toNat_ofNat]; dsimp only; omega)
  refine leads_loaded code [] off fuel _ decoded even rfl (owes_round ta tb te ab ea eb a0 b0 t0 e0
    (by rw [at_a]; exact read.field _ _ fit) (by rw [at_b]; exact write.field _ _ fit)
    (by rw [at_a, at_b]; exact apart_parts apart (part src) (part dst)) (fun _ _ => rfl) ?_)
  intro v out more only keep
  rw [at_a, at_b] at more
  rw [at_b] at only
  rw [at_a, at_b, at_e, step, step]
  have whole : Copy start out dst src (8 * (j + 1)) := by
    intro x lt
    have at_x (y : Word) (le : 8 * j ≤ x) : y + BitVec.ofNat 64 x =
        y + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (x - 8 * j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' le]
    by_cases old : x < 8 * j
    · rw [only _ fun s mem => ?_]
      · exact copy x old
      obtain rfl := List.mem_singleton.mp mem
      have := dst.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [at_x dst (by omega), at_x src (by omega), more _ (by omega), ← at_x src (by omega)]
      refine changes _ (outside_iff.mpr fun s mem hit => ?_)
      obtain rfl := List.mem_singleton.mp mem
      exact apart _ (hits_offset (n := n) (by omega)) hit
  have := next v out whole (changes.trans (only.parts fun s mem => ⟨_, List.mem_singleton.mpr rfl,
    List.mem_singleton.mp mem ▸ part dst⟩)) (frozen.trans keep) keep
  convert this using 2
  have cond : src + BitVec.ofNat 64 n = src + BitVec.ofNat 64 (8 * (j + 1)) ↔ 8 * (j + 1) = n := by
    constructor
    · intro eq
      have same := congrArg BitVec.toNat eq
      have := src.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at same
      omega
    · rintro rfl
      rfl
  simp only [cond]

/-- A loop of `k + 1` rounds copies its range of `n` bytes. -/
theorem leads_copyLoop {i : CodeImage} (code : Loaded p i m) (off fuel k n : Nat)
    (decoded : stretch i.bytes [] off fuel = some (copyRound a b e t))
    (even : Nat.beq (off % 2) 0 = true)
    (names : (t ≠ a ∧ t ≠ b ∧ t ≠ e ∧ a ≠ b ∧ e ≠ a ∧ e ≠ b) ∧ a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0 ∧ e ≠ 0)
    (count : n = 8 * (k + 1) ∧ n < 2 ^ 64)
    (at_ : pc = i.base + BitVec.ofNat 64 off) (at_a : r a = src) (at_b : r b = dst)
    (at_e : r e = src + BitVec.ofNat 64 n)
    (read : Span p.readable src n) (write : Span p.writable dst n) (apart : Apart (src, n) (dst, n))
    (next : ∀ v out, Copy m out dst src n → Changes [(dst, n)] m out → Frozen p m out →
      Leads p lib ⟨pc + 72#64, put (put (put r a (src + BitVec.ofNat 64 n)) b
          (dst + BitVec.ofNat 64 n)) t v, out⟩ post) :
    Leads p lib ⟨pc, r, m⟩ post := by
  subst at_
  obtain ⟨rfl, small⟩ := count
  suffices ∀ rounds j, j + rounds = k → ∀ q heap, q a = src + BitVec.ofNat 64 (8 * j) →
      q b = dst + BitVec.ofNat 64 (8 * j) → (∀ i, i ≠ a → i ≠ b → i ≠ t → q i = r i) →
      Copy m heap dst src (8 * j) → Changes [(dst, 8 * (k + 1))] m heap → Frozen p m heap →
      Leads p lib ⟨i.base + BitVec.ofNat 64 off, q, heap⟩ post from
    this k 0 (Nat.zero_add k) r m (by simpa using at_a) (by simpa using at_b)
      (fun _ _ _ _ => rfl) copy_zero .refl .refl
  have file {u v w x : Word} {q : Nat → Word} (others : ∀ i, i ≠ a → i ≠ b → i ≠ t → q i = r i) :
      put (put (put q a u) b v) t w = put (put (put r a u) b v) t w := by
    obtain ⟨_, a0, b0, t0, _⟩ := names
    funext i
    simp only [put_apply, a0, b0, t0, ite_false]
    split_ifs with one two three
    all_goals first | rfl | exact others i three two one
  intro rounds
  induction rounds with
  | zero =>
    intro j eq q heap qa qb others copy changes frozen
    obtain rfl : j = k := eq
    refine one_round (code.frozen frozen) off fuel decoded even names small (by omega) qa qb
      ((others e names.1.2.2.2.2.1 names.1.2.2.2.2.2 names.1.2.2.1.symm).trans at_e) read write
      apart copy changes frozen fun v out copy changes frozen _ => ?_
    rw [ite_eq_left rfl, file (x := v) others]
    exact next v out copy changes frozen
  | succ rounds ih =>
    intro j eq q heap qa qb others copy changes frozen
    refine one_round (code.frozen frozen) off fuel decoded even names small (by omega) qa qb
      ((others e names.1.2.2.2.2.1 names.1.2.2.2.2.2 names.1.2.2.1.symm).trans at_e) read write
      apart copy changes frozen fun v out copy changes frozen _ => ?_
    rw [ite_eq_right (by omega)]
    obtain ⟨⟨ta, tb, te, ab, ea, eb⟩, a0, b0, t0, e0⟩ := names
    refine ih (j + 1) (by omega) _ out ?_ ?_ ?_ copy changes frozen
    · simp only [put_apply, a0, b0, t0, ab, ta.symm, ite_false, ite_true]
    · simp only [put_apply, b0, t0, tb.symm, ite_false, ite_true]
    · intro i ia ib it
      simp only [put_apply, a0, b0, t0, ia, ib, it, ite_false, others i ia ib it]

end BtcLean.Impl.ISA.RV64.Go
