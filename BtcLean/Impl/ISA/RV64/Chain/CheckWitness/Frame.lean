import BtcLean.Consensus.BlockWitness
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Regs
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Saved
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Site
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Stage
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The frame of CheckWitnessMalleation of Core on RV64

  `CheckWitnessMalleation` saves nine words in a frame of 304 bytes. The functions that
  it calls use up to 16 KiB below that.

  Checked claims:
  * `Saved.copied`: the frame survives a call that keeps its bytes.
  * `exit`: the common end restores the registers and returns the result.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell : Word} {b : BtcLean.Block} {c segwit height : Nat}

/-- The frame survives a call that keeps its bytes. -/
theorem Saved.copied (h : Saved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 72#64) (r 2 - 72#64) 72)
    (guard : Copy mid heap cell cell 8) : Saved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := h
  constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The function returns the value of register 8. -/
theorem exit {v : Word} {post : State → Prop}
    (stack : Owned p.readable p.writable 16 (r 2 - 16688#64, 16688))
    (saved : Saved p lib cell r heap) (u2 : u 2 = r 2 - 304#64) (u18 : u 18 = cell)
    (kept : Keeps untouched u r) (u8 : u 8 = v)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 332#64, u, heap⟩ post := by
  have code' := saved.code .checkWitnessMalleation
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- What holds when the function has its result. -/
structure Halted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap

/-- The function changes a part of its stack. -/
theorem Stage.store {S : List (Word × Nat)} (stage : Stage p lib H cell c r m u heap)
    (stackTaken : H.Owned m (r 2 - 16688#64) 16688)
    (stateGap : Apart (r 2 - 16688#64, 16688) (r 12, 72)) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 2 - 16688#64, 16688)) :
    Since H [] (ranges r) c m mid ∧ FreshState p H (r 12) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (stage.step.owned stackTaken) (inside q mem)
  exact ⟨stage.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    stage.fresh.since step fun q mem => stateGap.mono (inside q mem)⟩

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
