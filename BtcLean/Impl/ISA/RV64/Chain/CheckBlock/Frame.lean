import BtcLean.Consensus.BlockStateless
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

/-- The proof of work of the header is valid. -/
abbrev Work (params : PowParams) (b : BtcLean.Block) : Prop :=
  params.checkProofOfWork b.header.hash b.header.bits = true

/-- All checks of a block that need no other data. -/
def Passed (params : PowParams) (b : BtcLean.Block) : Prop :=
  Work params b ∧ b.MerkleChecked ∧ checkBlockRule.check b = true

/-- What the caller of the check provides. A0 is the block, A1 the state and A2 the
parameters. A3 asks for the proof of work and A4 for the merkle root. -/
structure Site (p : Permissions) (H : Heap (Data p)) (params : PowParams)
    (b : BtcLean.Block) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 16752#64, 16752)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 16752#64) 16752
  /-- The header of the block. -/
  header : HeaderAt p (r 10) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt p (r 10 + 80#64) b.txs.val m
  /-- The flag for a block that has passed all checks. -/
  passed : Flag p H (r 10 + 104#64) (Passed params b) m
  /-- The flag for the merkle root. -/
  rooted : Flag p H (r 10 + 106#64) b.MerkleChecked m
  /-- The flags are not on the stack. -/
  flagGap : Apart (r 2 - 16752#64, 16752) (r 10 + 104#64, 3)
  /-- The flags are not in the state. -/
  flagState : Apart (r 11, 72) (r 10 + 104#64, 3)
  /-- The parameters. -/
  params : PowParamsAt p (r 12) params m
  /-- The network has no signatures on its blocks. -/
  unsigned : Given p 1 (r 12 + 336#64, 1) ∧ readLE m (r 12 + 336#64) 1 = 0#64
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 16752#64, 16752) (r 11, 72)
  /-- The texts for the rejection of the header. -/
  headerTexts : Constant p coreRV64HeaderTextsBase coreRV64HeaderTexts m
  /-- The texts for the rejections of the merkle root. -/
  rootTexts : Constant p coreRV64RootTextsBase coreRV64RootTexts m
  /-- The texts for the rejections of a transaction. -/
  txTexts : Constant p coreRV64TransactionTextsBase coreRV64TransactionTexts m
  /-- The texts for the rejections of the block. -/
  texts : Constant p coreRV64BlockTextsBase coreRV64BlockTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The maximum amount. -/
  money : MoneyLimit p m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The block is much smaller than the address space. -/
  small : b.strippedSize < 2 ^ 62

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
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 120#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem Saved.copied (h : Saved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 120#64) (r 2 - 120#64) 120)
    (guard : Copy mid heap cell cell 8) : Saved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := h
  constructor <;> rv_fact

/-- The registers that the function keeps after its first instructions. -/
structure Regs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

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

/-- The ranges that change until the function accepts or rejects. -/
abbrev ranges (r : Nat → Word) : List (Word × Nat) :=
  [(r 10 + 106#64, 1), (r 11, 72), (r 2 - 16752#64, 16752)]

/-- What holds at every place of the function. The changes of the frame cost `c` requests. -/
structure Stage (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The registers. -/
  regs : Regs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the merkle flag, the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 11) heap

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

/-- The two requests of the caller are in registers. -/
structure Wish (r u : Nat → Word) : Prop where
  /-- The block. -/
  u8 : u 8 = r 10
  /-- The wish for the merkle root. -/
  u18 : u 18 = r 14
  /-- The wish for the proof of work. -/
  u19 : u 19 = r 13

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
