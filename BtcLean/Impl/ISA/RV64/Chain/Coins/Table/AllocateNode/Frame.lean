import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Site

/-!
# The frame of the function that makes a node of a coin cache

`_M_allocate_node` has a frame of 48 bytes and saves four registers in it.

Checked claims:

* `NodeFrame.after`: the frame survives a step that leaves its 48 bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The frame. `c` is the cost so far, and `S` are the ranges that may have changed. -/
structure NodeFrame (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (S : List (Word × Nat)) (c : Nat) (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H cell heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 48#64
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The second argument. -/
  u9 : u 9 = r 11
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The guard. -/
  sg : readLE heap (r 2 - 40#64) 8 = readLE heap cell 8
  /-- Only the stack and the ranges `S` have changed. -/
  since : Since H [] ((r 2 - 4144#64, 4144) :: S) c m heap

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word}
  {S T : List (Word × Nat)} {c d : Nat} {r u w : Nat → Word} {m heap out : Memory}

/-- The frame after a step that leaves it alone. -/
theorem NodeFrame.after (h : NodeFrame p lib H cell S c r u m heap)
    (stack : H.Owned m (r 2 - 4144#64) 4144) (same : Frozen p heap out)
    (step : Since H [] T d heap out) (off : ∀ q ∈ T, Apart q (r 2 - 48#64, 48))
    (inside : ∀ q ∈ T, (∃ c ∈ (r 2 - 4144#64, 4144) :: S, Part q c) ∨ Unused H m q)
    (kept : Keeps [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u) :
    NodeFrame p lib H cell S (c + d) r w m out := by
  obtain ⟨setting, u2, keep, u18, u9, s1, s8, s9, s18, sg, since⟩ := h
  have own : H.Owned heap (r 2 - 48#64) 48 :=
    since.owned (taken_part stack (by region))
  have copy := step.copy own off
  have guard := fixed_copy same setting.host.guardFixed
  have total := since.trans step (by simp) inside
  have start := fun _ : Unit => setting.frozen same
  refine ⟨start (), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, total⟩
  · exact (kept 2 (by decide)).trans u2
  · intro i mem
    exact (kept i (by revert mem; decide +revert)).trans (keep i mem)
  · exact (kept 18 (by decide)).trans u18
  · exact (kept 9 (by decide)).trans u9
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
