import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.SetErase
import BtcLean.Impl.ISA.RV64.Chain.ValueOut

/-!
  # The frame of CheckTransaction in Core on RV64

  `CheckTransaction` makes the checks of a transaction that need no other data. It
  returns true, or it records a rejection in the state and returns false.

  Checked claims:
  * `txExit`: the function returns the value of register 20.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell : Word} {tx : Tx}

/-- What the caller of the check provides. A0 is the transaction and A1 the state. -/
structure TxSite (p : Permissions) (H : Heap (Data p)) (tx : Tx) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4816#64, 4816)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4816#64) 4816
  /-- The transaction. -/
  object : TxAt p (r 10) tx m
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 4816#64, 4816) (r 11, 72)
  /-- The texts of the rejections. -/
  texts : Constant p coreRV64TransactionTextsBase coreRV64TransactionTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The maximum amount. -/
  money : MoneyLimit p m
  /-- The transaction is much smaller than the address space. -/
  small : tx.strippedSize < 2 ^ 62

/-- The memory of the function's frame. -/
structure TxSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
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
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 88#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem TxSaved.copied (h : TxSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 88#64) (r 2 - 88#64) 88)
    (guard : Copy mid heap cell cell 8) : TxSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := h
  constructor <;> rv_fact

/-- The registers that the function keeps after its first instructions. -/
structure TxRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 272#64
  /-- The state. -/
  u18 : u 18 = r 11
  /-- The address of the guard. -/
  u19 : u 19 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The function returns the value of register 20. -/
theorem txExit {v : Word} {post : State → Prop}
    (stack : Owned p.readable p.writable 16 (r 2 - 4816#64, 4816))
    (saved : TxSaved p lib cell r heap) (regs : TxRegs cell r u) (u20 : u 20 = v)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 574#64, u, heap⟩ post := by
  have code' := saved.code .checkTransaction
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨u2, u18, u19, kept⟩ := regs
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- What holds at every place of the function. The changes of the frame cost `c` requests. -/
structure TxStage (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : TxSaved p lib cell r heap
  /-- The registers. -/
  regs : TxRegs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the stack and new blocks have changed. -/
  step : Since H [] [(r 2 - 4816#64, 4816)] c m heap

/-- The ends of the two vectors are in registers. -/
structure TxEnds (r : Nat → Word) (m : Memory) (u : Nat → Word) : Prop where
  /-- The transaction. -/
  u9 : u 9 = r 10
  /-- The first input. -/
  u22 : u 22 = readLE m (r 10) 8
  /-- The end of the inputs. -/
  u8 : u 8 = readLE m (r 10 + 8#64) 8
  /-- The first output. -/
  u20 : u 20 = readLE m (r 10 + 24#64) 8
  /-- The end of the outputs. -/
  u21 : u 21 = readLE m (r 10 + 32#64) 8

end BtcLean.Impl.ISA.RV64.Chain
