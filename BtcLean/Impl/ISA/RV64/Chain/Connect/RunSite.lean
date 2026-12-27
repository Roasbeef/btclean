import BtcLean.Impl.ISA.RV64.Chain.CalculateSequenceLocks
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState
import BtcLean.Impl.ISA.RV64.Chain.Connect.TxFit

/-!
# What the loop of `ConnectBlock` reads

These facts hold when the function is called, and nothing in the loop changes them: the block, the
entry of the block in the index with the entries before it, and the constants of the program.

Checked claims:

* `RunSite.object`: the address of a transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {r : Nat → Word} {C : ConnectContext} {txs : List Tx}
  {e : Word × BlockHeader} {rest : Branch} {b : Word} {i : Nat} {m heap : Memory}

/-- The arguments of the loop. The block at `r 11` has the transactions `txs`, whose pointers start
at `b`. Its entry in the index is `e`, and the entries before it are `rest`. -/
structure RunSite (p : Permissions) (lib : Library) (r : Nat → Word) (C : ConnectContext)
    (txs : List Tx) (e : Word × BlockHeader) (rest : Branch) (b : Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (connectStack r)
  /-- The transactions. -/
  block : TxsAt p (r 11 + 80#64) txs m
  /-- The start of their pointers. -/
  start : readLE m (r 11 + 80#64) 8 = b
  /-- Their number has 31 bits. -/
  few : txs.length < 2 ^ 31
  /-- The sizes of the transactions. -/
  fits : ∀ tx ∈ txs, TxFit tx
  /-- The branch in the index. -/
  branch : BranchAt p (e :: rest) m
  /-- Its tip is the block. -/
  tip : r 13 = e.1
  /-- The block is not the genesis block. -/
  some : rest ≠ []
  /-- The heights have 31 bits. -/
  low : rest.length + 2 ^ 16 ≤ 2 ^ 31
  /-- The height of the block. -/
  tall : C.height = rest.length
  /-- The headers before it. -/
  previous : C.previous = rest.headers
  /-- The witness rules come with the script hash rules. -/
  both : C.flags.witness = true → C.flags.p2sh = true
  /-- The constants for the numbers of records. -/
  inverses : Inverses p m
  /-- The maximum amount. -/
  money : MoneyLimit p m
  /-- The option to check the block only. -/
  option : r 15 = 0#64 ∨ r 15 = 1#64
  /-- The pointer to the object with the caches. -/
  manager : Given p 8 (r 10 + 80#64, 8)
  /-- The empty witness has its value. -/
  built : Built p lib emptyWitnessGuard m

/-- The pointer to a transaction. -/
theorem RunSite.object (h : RunSite p lib r C txs e rest b m) (same : Frozen p m heap)
    (lt : i < txs.length) : Given p 8 (b + BitVec.ofNat 64 (16 * i), 16) ∧ ∃ a,
      readLE heap (b + BitVec.ofNat 64 (16 * i)) 8 = a ∧ TxAt p a txs[i] heap := by
  obtain ⟨b', first, last, room, rows⟩ := (VectorAt.frozen h.block same).rows
  obtain rfl : b' = b := by
    rw [← first, h.block.header.first same 8 (by decide), h.start]
  obtain ⟨record, a, ptr, object⟩ := rows.at lt
  exact ⟨record, a, ptr, object⟩

end BtcLean.Impl.ISA.RV64.Chain
