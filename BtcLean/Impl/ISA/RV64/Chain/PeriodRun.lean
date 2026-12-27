import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.RV64.Chain.PeriodFacts

/-!
  # A run of btcd's loop over the periods

  The function has a slice with the nodes whose states it needs. The slice has room for `cap`
  nodes at `e`, and the first `j` places are in use. The map with the known states lies in
  the ranges `ms` and has the entries `c`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go BtcLean.Consensus

/-- The state of the function. The run may take `k` more from the heap. -/
structure PeriodRun (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (e : Word)
    (cap j : Nat) (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat)
    (r q : Nat → Word) (m heap : Memory) (k : Nat) : Prop where
  /-- The state of the run. -/
  now : Now G S ⟨r 2, [(r 2 + 8#64, 40), (J.i + 40#64, 4)] ++ J.old, J.cost, m⟩
    (r 2 + 18446744073709551416#64) (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96)
    [(r 2 + 18446744073709551416#64, 152), (r 2 + 18446744073709551568#64, 32),
      (r 2 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap)]
    [(r 2 + 18446744073709551416#64, 152), (r 2 + 18446744073709551568#64, 32),
      (r 2 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap), (r 13, 16)] [] k heap
  /-- The ranges of the map. -/
  pool : Pool G S ⟨r 2, [(r 2 + 8#64, 40), (J.i + 40#64, 4)] ++ J.old, J.cost, m⟩
    (r 2 + 18446744073709551416#64)
    [(r 2 + 18446744073709551416#64, 152), (r 2 + 18446744073709551568#64, 32),
      (r 2 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap), (r 13, 16)] ms heap
  /-- They are new or belonged to the map before. -/
  fresh : ∀ s ∈ ms, Fresh G m heap J.old s
  /-- The code is loaded. -/
  code : VoteCode G heap
  /-- The stack pointer. -/
  top : q 2 = r 2 + 18446744073709551416#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The return address. -/
  back : readLE heap (r 2 + 18446744073709551416#64) 8 = r 1
  /-- The methods of the question. -/
  methods : readLE heap (r 2 + 24#64) 8 = 0x5dd370#64
  /-- The object of the question. -/
  object : readLE heap (r 2 + 32#64) 8 = r 13
  /-- The cell with the map. -/
  cell : readLE heap (r 2 + 40#64) 8 = r 14
  /-- The number of blocks in a period. -/
  window : readLE heap (r 2 + 18446744073709551500#64) 4 = BitVec.ofNat 64 J.period
  /-- The question is still there. -/
  ask : CheckerAt G heap (r 13) J.d J.b
  /-- Nobody has the lock of the index. -/
  free : readLE heap (J.i + 40#64) 4 = 0#64
  /-- The slice can be written. -/
  list : Owned G.p.readable G.p.writable 8 (e, 8 * cap)
  /-- It meets none of the other ranges. -/
  far : Away (e, 8 * cap) [(r 2 + 18446744073709551416#64, 152), (r 2 + 8#64, 40),
    (J.i + 40#64, 4), (r 13, 16)]
  /-- The slice has room for its nodes. -/
  room : j ≤ cap ∧ cap < 2 ^ 32
  /-- The nodes in the slice. -/
  picks : Slots heap e j fun t => Go.back S J.a (t * J.period)
  /-- The map. -/
  map : W.holds heap J.p ms c
  /-- The states in the map are right. -/
  valid : ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s = J.code H
  /-- The vote had started at the ends of the periods in the slice. -/
  begun : ∀ t < j, ∀ s ∈ J.F.start, s ≤ medianTimePast (J.chain.drop (t * J.period))

end BtcLean.Impl.ISA.RV64.Chain
