import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.SetErase
import BtcLean.Impl.ISA.RV64.Chain.TxFrame.TxRegs
import BtcLean.Impl.ISA.RV64.Chain.TxFrame.TxSaved
import BtcLean.Impl.ISA.RV64.Chain.TxFrame.TxSite
import BtcLean.Impl.ISA.RV64.Chain.TxFrame.TxStage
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

/-- The frame survives a call that keeps its bytes. -/
theorem TxSaved.copied (h : TxSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 88#64) (r 2 - 88#64) 88)
    (guard : Copy mid heap cell cell 8) : TxSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := h
  constructor <;> rv_fact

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
