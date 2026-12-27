import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Regs
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Saved
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Site
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Stage
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Wish
import BtcLean.Impl.ISA.RV64.Chain.CheckBlockHeader
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.CheckTransaction

/-!
  # The frame of CheckBlock in Core on RV64

  `CheckBlock` makes the checks of a block that need no other data. It returns true, or
  it records a rejection in the state and returns false. A flag in the block remembers
  that the block has passed all checks.

  Checked claims:
  * `exit`: the function returns the value of register 24.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell : Word} {params : PowParams} {b : BtcLean.Block}

/-- The frame survives a call that keeps its bytes. -/
theorem Saved.copied (h : Saved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 120#64) (r 2 - 120#64) 120)
    (guard : Copy mid heap cell cell 8) : Saved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := h
  constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The function returns the value of register 24. -/
theorem exit {v : Word} {post : State → Prop}
    (stack : Owned p.readable p.writable 16 (r 2 - 16752#64, 16752))
    (saved : Saved p lib cell r heap) (u2 : u 2 = r 2 - 368#64) (u20 : u 20 = cell)
    (kept : Keeps [3, 4] u r) (u24 : u 24 = v)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩ post := by
  have code' := saved.code .checkBlock
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- The function changes a part of its stack. -/
theorem Stage.store {c : Nat} {S : List (Word × Nat)} (stage : Stage p lib H cell c r m u heap)
    (stackTaken : H.Owned m (r 2 - 16752#64) 16752)
    (stateGap : Apart (r 2 - 16752#64, 16752) (r 11, 72)) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 2 - 16752#64, 16752)) :
    Since H [] (ranges r) c m mid ∧ FreshState p H (r 11) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (stage.step.owned stackTaken) (inside q mem)
  exact ⟨stage.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    stage.fresh.since step fun q mem => stateGap.mono (inside q mem)⟩

/-- The transactions of the block are in registers. There are `n`. -/
structure Ends (r : Nat → Word) (m : Memory) (n : Nat) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The first pointer. -/
  u22 : u 22 = readLE m (r 10 + 80#64) 8
  /-- The end of the pointers. -/
  u21 : u 21 = readLE m (r 10 + 88#64) 8
  /-- The number of transactions. -/
  u26 : u 26 = BitVec.ofNat 64 n
  /-- The size of the pointers. -/
  u27 : u 27 = BitVec.ofNat 64 (16 * n)
  /-- The first pointer is also on the stack. -/
  first : readLE heap (r 2 - 368#64) 8 = readLE m (r 10 + 80#64) 8

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
