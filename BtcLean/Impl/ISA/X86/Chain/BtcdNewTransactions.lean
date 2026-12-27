import BtcLean.Impl.ISA.RV64.Chain.Go.NewTxList
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.X86.Chain.BtcdListLoop
import BtcLean.Impl.ISA.X86.Chain.Go.Width

/-!
  # The first call of btcd's Block.Transactions on x86-64

  The method makes the slice of the btcutil.Tx structures of a block and stores it in the
  structure of the block. Later calls return this slice.

  Checked claims:
  * `leads_newTransactions`: the first call makes one structure for each transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given NewTxList Off extends_keep)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {b : BtcLean.Block} {r : Nat → Word} {m : Memory}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The first call of Transactions. -/
theorem leads_newTransactions (rt : Runtime G) (types : MerkleTypes S) (code : ListCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 72#64, 32)] [] (G.deep + 112)
      (G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (few : b.txs.val.length ≤ 2 ^ 20) (at_ : NewBlockAt G S m (r 0) b) :
    Leads G.p G.lib ⟨btcdAMD64BlockTransactionsBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockTransactionsBase, r, f, m, fs⟩
        [(r 4 + 8#64, 8), (r 0 + 72#64, 32)]
        (G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee) fun q heap =>
          ∃ d bs, q 0 = d ∧ q 3 = BitVec.ofNat 64 b.txs.val.length ∧
            q 1 = BitVec.ofNat 64 b.txs.val.length ∧
            NewTxList G.base S m heap (r 0) d bs b.txs.val) := by
  have flag := rt.flag
  obtain ⟨shown, cells, -, own, msg, raw, empty, unset⟩ := at_
  have shown' : Shown (reads G.p) 8 (S.data (r 0), 128) := msg.shown
  have own' := msg.own
  have count := msg.count.len
  unfold Given.data at count own' shown'
  simp only [BitVec.add_assoc, addLiterals] at count
  obtain ⟨merkle, sizes⟩ := code
  have again := ready
  xgo_start 80
  xgo_run
  xgo_call rt.makeSlice _ _ _ _ _ 8 b.txs.val.length b.txs.val.length 8 with
    p older ⟨fresh, array, zeros⟩
  · exact types.txPointer.own
  · exact types.txPointer.read 0 8 8 (by decide)
  xgo_run
  xgo_meet 0x778f72 [0, 6] with q heap
  xgo_run 128
  xgo_width 184 1 b.txs.val.length [0, 4, 5, 14, 46, 47, 48] with v one
  xgo_run 234
  have cost : G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee -
      (G.fee + 2 * (8 * b.txs.val.length)) = b.txs.val.length * G.fee := by omega
  rw [cost] at now
  have held := now.stores (m' := storeLE 8 (storeLE 8 (storeLE 8 heap (r 0 + 72#64) (p 0))
    (r 4 + 18446744073709551576#64) (BitVec.ofNat 64 b.txs.val.length))
    (r 4 + 18446744073709551600#64) (p 0)) (by region)
  have off : Off G.base (p 0, 8 * b.txs.val.length) :=
    (now.made _ List.mem_cons_self).off now.first (List.forall_mem_nil _)
  have restart := held.keep (K := [])
    (w' := listCells r (r 0) (p 0) b.txs.val.length)
    (l' := [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 8), (r 0 + 72#64, 32),
      (p 0, 8 * b.txs.val.length), (r 4, 8)])
    (List.forall_mem_nil _) (by region) (by region) (fun _ _ => List.forall_mem_nil _)
  have room : ListRoom G r m (r 0) := {
    frame := frame
    below := below
    spill := spill
    cells := cells
    top := top
    high := again.stack.high
    link := link
    thread := thread
    zero := ⟨low_zero, high_zero⟩
    frame_away := by region
    link_away := by region
    spill_away := by region }
  refine (leads_listLoop (entry := btcdAMD64BlockTransactionsBase) (d := p 0) rt types room few
    shown own msg raw b.txs.val [] rfl _ (extends_keep held.world.still) _ _ _ (p 0)
    ⟨merkle, sizes⟩ restart (by xgo_midway)
    ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩
    ⟨by xtx_fact, by simp only [↓readPut]; rfl, by xtx_fact, by xtx_fact⟩ array (by region) off
    (fun _ => ?_) (by simp only [List.length_nil]; exact BitVec.add_zero _)
    (fun j lt => ?_)).mono fun t back => leave_onward held (by region) ?_ back fun out => ?_
  · simp only [↓readPut, txPlace, List.map_nil, List.sum_nil, Nat.add_zero]
    rw [Nat.add_comm, BitVec.ofNat_add]
  · simp only [readMemory]
  · simp only [readMemory]
  · obtain ⟨ptr, len, cap, ptr', len', cap', flag, bs, boxes⟩ := out
    have new := held.made _ List.mem_cons_self
    exact ⟨p 0, bs, ptr, len, cap, {
      ptr := ptr'
      len := len'
      cap := cap'
      flag := flag
      fresh := fun x hit => ⟨(new x hit).1, (new x hit).2.1, back.live x (new x hit).2.2.1,
        (new x hit).2.2.2⟩
      array := array
      boxes := { boxes with fresh := fun s mem => held.newer (boxes.fresh s mem) }
      away := fun s mem => (boxes.fresh s mem).apart (List.forall_mem_singleton.mpr
        fun x hit => (new x hit).2.2.1) (List.forall_mem_nil _) }⟩

end BtcLean.Impl.ISA.X86.Chain
