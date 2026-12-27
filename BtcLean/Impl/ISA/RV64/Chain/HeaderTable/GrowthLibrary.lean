import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The growth policy of hash tables in the C++ library on RV64

  `std::unordered_map` asks the C++ library before each insertion whether the
  table needs more buckets. The function `_M_need_rehash` computes with floating
  point numbers, so its code stays outside the proof. The contract covers a
  table with at most one node for each bucket.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_growthDouble`: a call of the function returns "no", or a new number of
    buckets with a bound that grows with the number of nodes. It is at least twice
    the old number.
  * `leads_growth`: the same claim without the last part.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {n k : Nat}

/-- Linked address of `_Prime_rehash_policy::_M_need_rehash`. -/
def coreRV64GrowthBase : Word := 0x894ffa

/-- What the function needs. A0 is the policy object. Its first field is the number one, the
highest load, in binary floating point. A1 is the number of buckets, A2 the number of nodes and
A3 the number of new nodes. -/
structure GrowthSite (p : Permissions) (s : State) : Prop where
  /-- The calling convention. -/
  abi : AbiEntry p 4096 s
  /-- The object. -/
  own : Owned p.readable p.writable 8 (s.regs 10, 16)
  /-- The object is not on the stack. -/
  gap : Apart (s.regs 2 - 4096, 4096) (s.regs 10, 16)
  /-- The highest load. -/
  factor : readLE s.mem (s.regs 10) 4 = 1065353216#64
  /-- The number of buckets has a bound. -/
  few : (s.regs 11).toNat ≤ 2 ^ 25
  /-- So has the number of nodes. -/
  small : (s.regs 12).toNat < 2 ^ 25
  /-- One node is new. -/
  one : s.regs 13 = 1#64

/-- The contract of `_M_need_rehash`. The low byte of A0 tells whether the table grows, and
A1 is the new number of buckets. It is at least twice the old one. -/
def growthLibrary (p : Permissions) : Library where
  ready s := s.pc = coreRV64GrowthBase ∧ GrowthSite p s
  reply s t := Back s t ∧ Changes ((s.regs 10 + 8#64, 8) :: heapScratch s) s.mem t.mem ∧
    (t.regs 10 &&& 255#64 = 0#64 ∨ t.regs 10 &&& 255#64 ≠ 0#64 ∧ ∃ n, 2 ≤ n ∧
      n ≤ 4 * (s.regs 12).toNat + 32 ∧ t.regs 11 = BitVec.ofNat 64 n ∧ 2 * (s.regs 11).toNat ≤ n)

/-- Every admitted call has a reply. -/
theorem growthLibrary_live (p : Permissions) (s : State) : ∃ t, (growthLibrary p).reply s t := by
  refine ⟨⟨s.regs 1, fun j => if j = 10 then 0#64 else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ite_eq_right fun eq => ?_⟩, .refl, .inl (by simp)⟩
  subst eq
  revert mem
  decide

/-- A call of `_M_need_rehash` for a policy object at `r 10` and a table with `n` buckets and
`k` nodes. The number of buckets at least doubles. -/
theorem leads_growthDouble (cover : lib.Covers (growthLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (own : Owned p.readable p.writable 8 (r 10, 16))
    (gap : Apart (r 2 - 4096#64, 4096) (r 10, 16)) (factor : readLE m (r 10) 4 = 1065353216#64)
    (count : r 11 = BitVec.ofNat 64 n) (few : n ≤ 2 ^ 25) (size : r 12 = BitVec.ofNat 64 k)
    (small : k < 2 ^ 25) (one : r 13 = 1#64) :
    Leads p lib ⟨8998906#64, r, m⟩ (Returned ⟨8998906#64, r, m⟩
      [(r 10 + 8#64, 8), (r 2 - 4096#64, 4096)] fun q _ => q 10 &&& 255#64 = 0#64 ∨
        q 10 &&& 255#64 ≠ 0#64 ∧ ∃ n', 2 ≤ n' ∧ n' ≤ 4 * k + 32 ∧ q 11 = BitVec.ofNat 64 n' ∧
          2 * n ≤ n') := by
  have size' : (r 12).toNat = k := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have count' : (r 11).toNat = n := by rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨8998906#64, r, m⟩ ⟨rfl, abi_entry link stack _, own, gap,
    factor, by simpa only [count'] using few, by simpa only [size'] using small, one⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, answer⟩ := allowed t reply
  simp only [size', count'] at answer
  exact ⟨back, changes, answer⟩

/-- The same call without the claim that the number of buckets doubles. -/
theorem leads_growth (cover : lib.Covers (growthLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (own : Owned p.readable p.writable 8 (r 10, 16))
    (gap : Apart (r 2 - 4096#64, 4096) (r 10, 16)) (factor : readLE m (r 10) 4 = 1065353216#64)
    (count : r 11 = BitVec.ofNat 64 n) (few : n ≤ 2 ^ 25) (size : r 12 = BitVec.ofNat 64 k)
    (small : k < 2 ^ 25) (one : r 13 = 1#64) :
    Leads p lib ⟨8998906#64, r, m⟩ (Returned ⟨8998906#64, r, m⟩
      [(r 10 + 8#64, 8), (r 2 - 4096#64, 4096)] fun q _ => q 10 &&& 255#64 = 0#64 ∨
        q 10 &&& 255#64 ≠ 0#64 ∧ ∃ n, 2 ≤ n ∧ n ≤ 4 * k + 32 ∧ q 11 = BitVec.ofNat 64 n) :=
  (leads_growthDouble cover link stack own gap factor count few size small one).mono
    fun _ ⟨back, changes, answer⟩ => ⟨back, changes, answer.imp_right fun ⟨grows, n', two, few,
      eq, _⟩ => ⟨grows, n', two, few, eq⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
