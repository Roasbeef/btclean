import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary

/-!
  # Three more functions of the C libraries on RV64

  Core's compiler emits calls to `memmove` and `memcmp`. The bit count of a
  word is a call to `__clzdi2`, because the base instruction set has no
  instruction for it. The contract has the same form as the one for `memcpy`.
  A function may use 4 KiB below the stack pointer.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_move`: after `memmove` the destination has the old bytes of the
    source, also if the two overlap.
  * `leads_compare`: `memcmp` returns the order of the first pair of bytes
    that differ, and zero if there is none.
  * `leads_leadingZeros`: `__clzdi2` returns the number of leading zeros.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (AbiEntry Copying Copied heapScratch)
open Wide

/-- Linked address of memmove@plt. -/
def coreRV64MemmovePLTBase : Word := 0x615d0

/-- Linked address of memcmp@plt. -/
def coreRV64MemcmpPLTBase : Word := 0x60d90

/-- Linked address of __clzdi2@plt. -/
def coreRV64ClzPLTBase : Word := 0x60cc0

/-- Both arguments of a comparison can be read and are not on the stack of the
function. A0 and A1 are the addresses and A2 is the size. -/
def Comparing (p : Permissions) (s : State) : Prop :=
  Span p.readable (s.regs 10) (s.regs 12).toNat ∧ Span p.readable (s.regs 11) (s.regs 12).toNat ∧
    DisjointRead (s.regs 2 - 4096) 4096 (s.regs 10) (s.regs 12).toNat ∧
    DisjointRead (s.regs 2 - 4096) 4096 (s.regs 11) (s.regs 12).toNat

/-- The number `v` is the result of a comparison of `n` bytes at `a` and `b`.
Its sign is the order of the first bytes that differ. -/
def Order (m : Memory) (a b : Word) (n : Nat) (v : Word) : Prop :=
  ∃ x : BitVec 32, v = x.signExtend 64 ∧ ((∀ i < n, m (a + word i) = m (b + word i)) → x = 0#32) ∧
    ∀ i < n, (∀ j < i, m (a + word j) = m (b + word j)) → m (a + word i) ≠ m (b + word i) →
      x ≠ 0#32 ∧ (x.toInt < 0 ↔ (m (a + word i)).toNat < (m (b + word i)).toNat)

/-- The contract of the three functions, selected by the program counter. -/
def moveLibrary (p : Permissions) : Library where
  ready s := AbiEntry p 4096 s ∧
    (s.pc = coreRV64MemmovePLTBase ∧ Copying p s ∨ s.pc = coreRV64MemcmpPLTBase ∧ Comparing p s ∨
      s.pc = coreRV64ClzPLTBase ∧ s.regs 10 ≠ 0#64)
  reply s t := CoreSha.Back s t ∧ (s.pc = coreRV64MemmovePLTBase → Copied s t) ∧
    (s.pc = coreRV64MemcmpPLTBase → Changes (heapScratch s) s.mem t.mem ∧
      Order s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat (t.regs 10)) ∧
    (s.pc = coreRV64ClzPLTBase → Changes (heapScratch s) s.mem t.mem ∧
      t.regs 10 = BitVec.ofNat 64 (63 - Nat.log2 (s.regs 10).toNat))

/-- Every comparison has a result. -/
theorem order_exists (m : Memory) (a b : Word) (n : Nat) : ∃ v, Order m a b n v := by
  classical
  by_cases all : ∀ i < n, m (a + word i) = m (b + word i)
  · exact ⟨_, 0#32, rfl, fun _ => rfl, fun i lt _ ne => absurd (all i lt) ne⟩
  · have some : ∃ i, i < n ∧ m (a + word i) ≠ m (b + word i) := by
      by_contra none
      exact all fun i lt => by_contra fun ne => none ⟨i, lt, ne⟩
    let k := Nat.find some
    obtain ⟨lt, ne⟩ : k < n ∧ m (a + word k) ≠ m (b + word k) := Nat.find_spec some
    have first (j : Nat) (less : j < k) : m (a + word j) = m (b + word j) :=
      by_contra fun other => Nat.find_min some less ⟨by omega, other⟩
    refine ⟨_, if (m (a + word k)).toNat < (m (b + word k)).toNat then -1#32 else 1#32, rfl,
      fun same => absurd (same k lt) ne, fun i _ before other => ?_⟩
    obtain rfl : i = k := by
      rcases Nat.lt_trichotomy i k with less | eq | more
      · exact absurd (first i less) other
      · exact eq
      · exact absurd (before k more) ne
    split_ifs with less
    · exact ⟨by decide, iff_of_true (by decide) less⟩
    · exact ⟨by decide, iff_of_false (by decide) less⟩

/-- Every admitted call has a reply. -/
theorem moveLibrary_live (p : Permissions) (s : State) (h : (moveLibrary p).ready s) :
    ∃ t, (moveLibrary p).reply s t := by
  rcases h.2 with ⟨at_, _⟩ | ⟨at_, _⟩ | ⟨at_, _⟩
  · refine ⟨⟨s.regs 1, s.regs, fun x => if (x - s.regs 10).toNat < (s.regs 12).toNat then
      s.mem (s.regs 11 + (x - s.regs 10)) else s.mem x⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ =>
        ⟨fun x gap => ?_, fun i lt => ?_, rfl⟩, fun other => ?_, fun other => ?_⟩
    · exact ite_eq_right (Nat.not_lt.mpr (gap (s.regs 10, (s.regs 12).toNat) (.head _)))
    · have small := (s.regs 12).isLt
      have back : s.regs 10 + word i - s.regs 10 = word i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have size : (word i).toNat = i := by
        rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [back, size, lt, ↓reduceIte]
    all_goals
      rw [at_] at other
      exact absurd other (by decide)
  · obtain ⟨v, order⟩ := order_exists s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat
    refine ⟨⟨s.regs 1, fun j => if j = 10 then v else s.regs j, s.mem⟩, ⟨rfl, rfl, fun j mem => ?_⟩,
      fun other => ?_, fun _ => ⟨fun _ _ => rfl, order⟩, fun other => ?_⟩
    · exact ite_eq_right (by rintro rfl; revert mem; decide)
    all_goals
      rw [at_] at other
      exact absurd other (by decide)
  · refine ⟨⟨s.regs 1, fun j => if j = 10 then BitVec.ofNat 64 (63 - Nat.log2 (s.regs 10).toNat)
      else s.regs j, s.mem⟩, ⟨rfl, rfl, fun j mem => ?_⟩, fun other => ?_, fun other => ?_,
      fun _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ite_eq_right (by rintro rfl; revert mem; decide)
    all_goals
      rw [at_] at other
      exact absurd other (by decide)

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {n al be : Nat}

private theorem entry (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (pc : Word) :
    AbiEntry p 4096 ⟨pc, r, m⟩ := by
  refine ⟨?_, link, stack.read, stack.write⟩
  have := stack.aligned
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
  omega

/-- A call of `memmove`. -/
theorem leads_move (cover : lib.Covers (moveLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (size : r 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 64) (src : Shown p.readable al (r 11, n))
    (dst : Owned p.readable p.writable be (r 10, n)) (one : Apart (r 2 - 4096#64, 4096) (r 11, n))
    (two : Apart (r 2 - 4096#64, 4096) (r 10, n)) :
    Leads p lib ⟨398800#64, r, m⟩ (Returned ⟨398800#64, r, m⟩ [(r 10, n), (r 2 - 4096#64, 4096)]
      fun q heap => q 10 = r 10 ∧ Copy m heap (r 10) (r 11) n) := by
  have count : (r 12).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨ready, live, allowed⟩ := cover ⟨398800#64, r, m⟩ ⟨entry link stack _, .inl ⟨rfl, by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [count]
    · exact src.read
    · exact dst.write
    · exact one.reads
    · exact two.reads⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, copied, _⟩ := allowed t reply
  obtain ⟨changes, bytes, result⟩ := copied rfl
  simp only [count, heapScratch] at changes bytes
  exact ⟨back, changes, result, bytes⟩

/-- A call of `memcmp`. -/
theorem leads_compare (cover : lib.Covers (moveLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (size : r 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 64) (left : Shown p.readable al (r 10, n))
    (right : Shown p.readable be (r 11, n)) (one : Apart (r 2 - 4096#64, 4096) (r 10, n))
    (two : Apart (r 2 - 4096#64, 4096) (r 11, n)) :
    Leads p lib ⟨396688#64, r, m⟩ (Returned ⟨396688#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q _ => Order m (r 10) (r 11) n (q 10)) := by
  have count : (r 12).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨ready, live, allowed⟩ := cover ⟨396688#64, r, m⟩ ⟨entry link stack _, .inr <| .inl <| by
    refine ⟨rfl, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [count]
    · exact left.read
    · exact right.read
    · exact one.reads
    · exact two.reads⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, _, compared, _⟩ := allowed t reply
  obtain ⟨changes, order⟩ := compared rfl
  simp only [count, heapScratch] at changes order
  exact ⟨back, changes, order⟩

/-- A call of `__clzdi2`. -/
theorem leads_leadingZeros (cover : lib.Covers (moveLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (some : r 10 ≠ 0#64) :
    Leads p lib ⟨396480#64, r, m⟩ (Returned ⟨396480#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q _ => q 10 = BitVec.ofNat 64 (63 - Nat.log2 (r 10).toNat)) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨396480#64, r, m⟩
    ⟨entry link stack _, .inr <| .inr ⟨rfl, some⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, _, _, counted⟩ := allowed t reply
  obtain ⟨changes, result⟩ := counted rfl
  exact ⟨back, changes, result⟩

end BtcLean.Impl.ISA.RV64.Chain
