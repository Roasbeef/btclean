import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The growth policy of hash tables in the C++ library on x86-64

  `std::unordered_map` asks the C++ library before each insertion whether the
  table needs more buckets. The function `_M_need_rehash` computes with floating
  point numbers, so its code stays outside the proof. The contract covers a
  table with at most one node for each bucket.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_growth`: a call of the function returns "no", or a new number of
    buckets with a bound that grows with the number of nodes.
  * `leads_growthDouble`: the new number is at least twice the old one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {n k : Nat}

/-- Linked address of `_Prime_rehash_policy::_M_need_rehash`. -/
def coreAMD64GrowthBase : Word := 0xb51f40

/-- What the function needs. RDI is the policy object. Its first field is the number one, the
highest load, in binary floating point. RSI is the number of buckets, RDX the number of nodes
and RCX the number of new nodes. -/
structure GrowthSite (p : Permissions) (s : State) : Prop where
  /-- The calling convention. -/
  abi : SysVEntry p 4096 s
  /-- The object. -/
  own : Owned (reads p) (writes p) 8 (s.regs 7, 16)
  /-- The object is not on the stack. -/
  gap : Apart (s.regs 4 - 4096#64, 4104) (s.regs 7, 16)
  /-- The highest load. -/
  factor : readLE s.mem (s.regs 7) 4 = 1065353216#64
  /-- The number of buckets has a bound. -/
  few : (s.regs 6).toNat ≤ 2 ^ 25
  /-- So has the number of nodes. -/
  small : (s.regs 2).toNat < 2 ^ 25
  /-- One node is new. -/
  one : s.regs 1 = 1#64

/-- The contract of `_M_need_rehash`. AL tells whether the table grows, and RDX is the new
number of buckets. -/
def growthLibrary (p : Permissions) : Library where
  ready s := s.pc = coreAMD64GrowthBase ∧ GrowthSite p s
  reply s t := CoreSha.Back s t ∧ Changes [(s.regs 7 + 8#64, 8), scratch s] s.mem t.mem ∧
    ((t.regs 0).setWidth 8 = 0#8 ∨ (t.regs 0).setWidth 8 ≠ 0#8 ∧ ∃ n, 2 ≤ n ∧
      n ≤ 4 * (s.regs 2).toNat + 32 ∧ t.regs 2 = BitVec.ofNat 64 n ∧ 2 * (s.regs 6).toNat ≤ n)

/-- Every admitted call has a reply. -/
theorem growthLibrary_live (p : Permissions) (s : State) : ∃ t, (growthLibrary p).reply s t := by
  refine ⟨{ s with
    pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then 0
      else if j = dfSlot then 0 else s.regs j }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, .refl,
    .inl rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]

/-- A call of `_M_need_rehash` for a policy object at RDI and a table with `n` buckets and
`k` nodes. A new number of buckets is at least twice `n`. -/
theorem leads_growthDouble (cover : lib.Covers (growthLibrary p))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (own : Owned (reads p) (writes p) 8 (r 7, 16))
    (gap : Apart (r 4 - 4096#64, 4104) (r 7, 16)) (factor : readLE m (r 7) 4 = 1065353216#64)
    (count : r 6 = BitVec.ofNat 64 n) (few : n ≤ 2 ^ 25) (size : r 2 = BitVec.ofNat 64 k)
    (small : k < 2 ^ 25) (one : r 1 = 1#64) :
    Leads p lib ⟨11870016#64, r, f, m, fs⟩ (Returned saved ⟨11870016#64, r, f, m, fs⟩
      [(r 7 + 8#64, 8), (r 4 - 4096#64, 4096)] fun q _ => (q 0).setWidth 8 = 0#8 ∨
        (q 0).setWidth 8 ≠ 0#8 ∧ ∃ n', 2 ≤ n' ∧ n' ≤ 4 * k + 32 ∧ q 2 = BitVec.ofNat 64 n' ∧
          2 * n ≤ n') := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  have size' : (r 2).toNat = k := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have count' : (r 6).toNat = n := by rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨11870016#64, r, f, m, fs⟩
    ⟨rfl, ⟨by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
      omega, ⟨top.read, link⟩, df, low.read, low.write⟩, own, gap, factor,
      by simpa only [count'] using few, by simpa only [size'] using small, one⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, answer⟩ := allowed t reply
  simp only [size', count'] at answer
  exact .of back changes answer

/-- The same call without the claim that the number of buckets doubles. -/
theorem leads_growth (cover : lib.Covers (growthLibrary p))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (own : Owned (reads p) (writes p) 8 (r 7, 16))
    (gap : Apart (r 4 - 4096#64, 4104) (r 7, 16)) (factor : readLE m (r 7) 4 = 1065353216#64)
    (count : r 6 = BitVec.ofNat 64 n) (few : n ≤ 2 ^ 25) (size : r 2 = BitVec.ofNat 64 k)
    (small : k < 2 ^ 25) (one : r 1 = 1#64) :
    Leads p lib ⟨11870016#64, r, f, m, fs⟩ (Returned saved ⟨11870016#64, r, f, m, fs⟩
      [(r 7 + 8#64, 8), (r 4 - 4096#64, 4096)] fun q _ => (q 0).setWidth 8 = 0#8 ∨
        (q 0).setWidth 8 ≠ 0#8 ∧ ∃ n, 2 ≤ n ∧ n ≤ 4 * k + 32 ∧ q 2 = BitVec.ofNat 64 n) :=
  (leads_growthDouble cover link df stack top own gap factor count few size small one).mono
    fun _ back => ⟨back.pc, back.top, back.kept, back.tls, back.direction, back.changes,
      back.out.imp_right fun ⟨grows, n', two, few, eq, _⟩ => ⟨grows, n', two, few, eq⟩⟩

end BtcLean.Impl.ISA.X86.Chain
