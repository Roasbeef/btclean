import BtcLean.Consensus.BlockWitness
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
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

/-- The rule for a block that needs a commitment. -/
abbrev Committed (b : BtcLean.Block) : Prop := b.WitnessMalleationChecked 0 0

/-- What the caller of the check provides. A0 is the block and A2 the state. A1 tells whether
the block needs a commitment. -/
structure Site (p : Permissions) (H : Heap (Data p)) (segwit height : Nat) (b : BtcLean.Block)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 16688#64, 16688)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 16688#64) 16688
  /-- The transactions of the block. -/
  txs : TxsAt p (r 10 + 80#64) b.txs.val m
  /-- The flag for a block with a valid commitment. -/
  flag : Flag p H (r 10 + 105#64) (Committed b) m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 2 - 16688#64, 16688) (r 10 + 105#64, 1)
  /-- The commitment is needed from the activation height on. -/
  wanted : r 11 ≠ 0#64 ↔ segwit ≤ height
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 12) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 16688#64, 16688) (r 12, 72)
  /-- The flag is not in the state. -/
  flagState : Apart (r 12, 72) (r 10 + 105#64, 1)
  /-- The texts for the rejections. -/
  texts : Constant p coreRV64CommitmentTextsBase coreRV64CommitmentTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The first transaction has an input. -/
  spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []
  /-- The number of its outputs fits a signed number of 32 bits. -/
  short : ∀ tx ∈ b.txs.val.head?, tx.body.outputs.val.length < 2 ^ 31

/-- The memory of the function's frame. -/
structure Saved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 72#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem Saved.copied (h : Saved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 72#64) (r 2 - 72#64) 72)
    (guard : Copy mid heap cell cell 8) : Saved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := h
  constructor <;> rv_fact

/-- The registers that the function never touches. -/
abbrev untouched : List Nat := [3, 4, 23, 24, 25, 26, 27]

/-- The registers that the function keeps after its first instructions. -/
structure Regs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The state. -/
  u8 : u 8 = r 12
  /-- The block. -/
  u9 : u 9 = r 10
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r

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

/-- The ranges that change outside the final store. -/
abbrev ranges (r : Nat → Word) : List (Word × Nat) :=
  [(r 12, 72), (r 2 - 16688#64, 16688)]

/-- What holds at every place of the function. The changes cost `c` requests. -/
structure Stage (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The registers. -/
  regs : Regs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 12) heap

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
