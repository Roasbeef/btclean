import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.PeriodLibs
import BtcLean.Impl.ISA.X86.Chain.ThresholdCall

/-!
  # What btcd's loop over the periods relies on, on x86-64

  These facts do not change during the run.

  Checked claims:
  * `PeriodFacts.block`: the last block of a period, its parent and what the index knows.
  * `PeriodFacts.none`: there is no block behind the first period.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CheckerAt Given IndexView WindowAt back)
open BtcLean.Impl.ISA.RV64.Chain (PeriodBlock PeriodSite VoteSite)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus Wide Go BlockRules

/-- The inputs of the run that started with the registers `r` and the memory `m`. -/
structure PeriodFacts (G : Program) (S : Given) (V : IndexView) (J : PeriodSite)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The index of the chain. -/
  site : VoteSite G.base S V J.T J.b J.i J.f J.n
  /-- The parameters of the fork. -/
  fork : ForkAt G S J.d J.b J.F
  /-- The parameters of the network. -/
  window : WindowAt G.base S J.b J.period J.threshold
  /-- A period has more than one block. -/
  two : 2 ≤ J.period
  /-- The blocks. -/
  nodes : ChainAt G.base S J.a J.chain
  /-- They fill the periods. -/
  len : J.chain.length = J.count * J.period
  /-- There is a limit for the number of periods. -/
  few : J.count < 2 ^ 24
  /-- The heights are small. -/
  low : J.chain.length < 2 ^ 31
  /-- The index knows the blocks. -/
  known : ∀ l x t, J.chain = l ++ x :: t → J.T x.hash = x :: t
  /-- The cell with the map can be read. -/
  shown : Shown (reads G.p) 8 (r 6, 8)
  /-- No function changes it. -/
  own : Within S.I (r 6, 8)
  /-- The map. -/
  map : readLE S.start (r 6) 8 = J.p
  /-- The spill area of the caller. -/
  spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40)
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (r 4 + 18446744073709551416#64, 200)
  /-- It meets no other range. -/
  away : Away (r 4 + 18446744073709551416#64, 200)
    [(r 4 + 8#64, 40), (J.i + 40#64, 4), (r 7, 16)]
  /-- The spill area does not. -/
  away₁ : Away (r 4 + 8#64, 40) [(J.i + 40#64, 4), (r 7, 16)]
  /-- The lock of the index meets neither the return address nor the question. -/
  away₂ : Away (J.i + 40#64, 4) [(r 4, 8), (r 7, 16)]
  /-- XMM15 is zero. -/
  zero : r 46 = 0#64 ∧ r 47 = 0#64
  /-- The goroutine. -/
  thread : r 14 = G.thread
  /-- The return address can be read. -/
  home : Shown (reads G.p) 8 (r 4, 8)
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The return addresses of the callees lie on the stack. -/
  below : (r 4 + 18446744073709551416#64).toNat + 8 ≤ G.top

variable {G : Program} {S : Given} {V : IndexView} {J : PeriodSite} {r : Nat → Word} {m : Memory}
  {j : Nat}

/-- The last block of a period. -/
theorem PeriodFacts.block (h : PeriodFacts G S V J r m) (lt : j < J.count) :
    ∃ x y l, PeriodBlock G.base S J j x y l := by
  have two := h.two
  have low := h.low
  have len : (J.chain.drop (j * J.period)).length = (J.count - j) * J.period := by
    rw [List.length_drop, h.len, ← Nat.sub_mul]
  have some : J.period ≤ (J.count - j) * J.period := Nat.le_mul_of_pos_left _ (by omega)
  have full : j * J.period ≤ J.chain.length := by
    rw [h.len]
    exact Nat.mul_le_mul_right _ lt.le
  have chain := h.nodes.drop full
  have known := h.known
  rw [← List.take_append_drop (j * J.period) J.chain] at known
  rw [List.length_drop] at len
  obtain ⟨x, t, eq⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (l := J.chain.drop (j * J.period)) (by rw [List.length_drop]; omega))
  have size := congrArg List.length eq
  rw [List.length_drop, List.length_cons] at size
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (l := t) (by omega))
  rw [List.length_cons] at size
  rw [eq] at chain known
  exact ⟨x, y, l, eq, chain, known _ _ _ rfl,
    known (J.chain.take (j * J.period) ++ [x]) y l (by simp), by omega, by omega⟩

/-- There is no block behind the first period. -/
theorem PeriodFacts.none (h : PeriodFacts G S V J r m) :
    back S J.a (J.count * J.period) = 0#64 := by
  have chain := h.nodes.drop h.len.ge
  rwa [List.drop_of_length_le h.len.le, ChainAt] at chain

end BtcLean.Impl.ISA.X86.Chain
