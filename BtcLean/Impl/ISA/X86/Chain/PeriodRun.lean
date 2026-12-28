import BtcLean.Impl.ISA.RV64.Chain.Go.HashKey
import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.PeriodFacts
import BtcLean.Impl.ISA.X86.Chain.VoteCode

/-!
  # A run of btcd's loop over the periods on x86-64

  The function has a slice with the nodes whose states it needs. The slice has room for `cap`
  nodes at `e`, and the first `j` places are in use. The map with the known states lies in
  the ranges `ms` and has the entries `c`.

  The frame has a part for the loop variables, an array for the first four nodes of the slice
  and a part with the saved frame pointer.

  Checked claims: none. This module describes the run.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CheckerAt Fresh Given Now Pool Slots StateView back hashKey)
open BtcLean.Impl.ISA.RV64.Chain (PeriodSite)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

/-- The state of the function. The run may take `k` more from the heap. -/
structure PeriodRun (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (e : Word)
    (cap j : Nat) (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat)
    (r q : Nat → Word) (m heap : Memory) (k : Nat) : Prop where
  /-- The state of the run. -/
  now : Now G.base S ⟨r 4, [(r 4 + 8#64, 40), (J.i + 40#64, 4)] ++ J.old, J.cost, m⟩
    (r 4 + 18446744073709551416#64) (G.deep + 1080)
    [(r 4 + 18446744073709551416#64, 144), (r 4 + 18446744073709551560#64, 32),
      (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap)]
    [(r 4 + 18446744073709551416#64, 144), (r 4 + 18446744073709551560#64, 32),
      (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap),
      (r 4, 8), (r 7, 16)] [] k heap
  /-- The ranges of the map. -/
  pool : Pool G.base S ⟨r 4, [(r 4 + 8#64, 40), (J.i + 40#64, 4)] ++ J.old, J.cost, m⟩
    (r 4 + 18446744073709551416#64)
    [(r 4 + 18446744073709551416#64, 144), (r 4 + 18446744073709551560#64, 32),
      (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap),
      (r 4, 8), (r 7, 16)] ms heap
  /-- They are new or belonged to the map before. -/
  fresh : ∀ s ∈ ms, Fresh G.base m heap J.old s
  /-- The code is loaded. -/
  code : VoteCode G heap
  /-- The registers and the saved words. -/
  mid : Midway G 192 r m q heap
  /-- The methods of the question. -/
  methods : readLE heap (r 4 + 24#64) 8 = btcdAMD64CheckerTableBase
  /-- The object of the question. -/
  object : readLE heap (r 4 + 32#64) 8 = r 7
  /-- The cell with the map. -/
  cell : readLE heap (r 4 + 40#64) 8 = r 6
  /-- The number of blocks in a period. -/
  window : readLE heap (r 4 + 18446744073709551492#64) 4 = BitVec.ofNat 64 J.period
  /-- The question is still there. -/
  ask : CheckerAt G.base heap (r 7) J.d J.b
  /-- Nobody has the lock of the index. -/
  free : readLE heap (J.i + 40#64) 4 = 0#64
  /-- The slice can be written. -/
  list : Owned (reads G.p) (writes G.p) 8 (e, 8 * cap)
  /-- It meets none of the other ranges. -/
  far : Away (e, 8 * cap) [(r 4 + 18446744073709551416#64, 144),
    (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (r 4, 8),
    (r 7, 16)]
  /-- The slice has room for its nodes. -/
  room : j ≤ cap ∧ cap < 2 ^ 32
  /-- The nodes in the slice. -/
  picks : Slots heap e j fun t => back S J.a (t * J.period)
  /-- The map. -/
  map : W.holds heap J.p ms c
  /-- The states in the map are right. -/
  valid : ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s = J.code H
  /-- The vote had started at the ends of the periods in the slice. -/
  begun : ∀ t < j, ∀ s ∈ J.F.start, s ≤ medianTimePast (J.chain.drop (t * J.period))

end BtcLean.Impl.ISA.X86.Chain
