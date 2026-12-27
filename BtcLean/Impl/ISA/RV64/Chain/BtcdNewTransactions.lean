import BtcLean.Impl.ISA.RV64.Chain.BtcdListLoop

/-!
  # The first call of btcd's Block.Transactions on RV64

  The method makes the slice of the btcutil.Tx structures of a block and stores it in the
  structure of the block. Later calls return this slice.

  Checked claims:
  * `leads_newTransactions`: the first call makes one structure for each transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {b : BtcLean.Block} {r : Nat → Word} {m : Memory}

/-- The slice and the structures that the method makes. The array is at `d` and the
structures are at `bs`. All of them are new since the memory `m`. -/
structure NewList (G : Program) (S : Given) (m heap : Memory) (a d : Word) (bs : List Word)
    (txs : List Tx) : Prop where
  /-- The block has the slice. -/
  ptr : readLE heap (a + 72#64) 8 = d
  /-- It has the length. -/
  len : readLE heap (a + 80#64) 8 = BitVec.ofNat 64 txs.length
  /-- It has the capacity. -/
  cap : readLE heap (a + 88#64) 8 = BitVec.ofNat 64 txs.length
  /-- The flag is set. -/
  flag : readLE heap (a + 96#64) 1 = 1#64
  /-- The array is new. -/
  fresh : Fresh G m heap [] (d, 8 * txs.length)
  /-- It can be written. -/
  array : Owned G.p.readable G.p.writable 8 (d, 8 * txs.length)
  /-- The structures. -/
  boxes : NewBoxes G S m heap d bs txs
  /-- They do not meet the array. -/
  away : ∀ s ∈ boxRanges bs, Away s [(d, 8 * txs.length)]

/-- The method finds the size of the count without a call. -/
theorem leads_countWidth {n : Nat} {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdMerkleRV64.image m) (few : n ≤ 2 ^ 20) (at5 : r 5 = BitVec.ofNat 64 n)
    (next : ∀ q, q 2 = r 2 → q 27 = r 27 → q 10 = r 10 → q 5 = BitVec.ofNat 64 (width n) →
      Leads G.p G.lib ⟨0x2b770c#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2b76de#64, r, m⟩ post := by
  have value : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  unfold width at next
  go_run
  rw [value]
  by_cases one : n < 253
  · rw [ite_eq_right (by omega)]
    go_run 172
    exact next _ (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut, ite_eq_left one])
  rw [ite_eq_left (by omega)]
  rw [ite_eq_right one] at next
  go_run
  by_cases two : n < 2 ^ 16
  · rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run 172
    exact next _ (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut, ite_eq_left two])
  rw [ite_eq_left (by simp only [BitVec.toNat_ofNat]; omega)]
  rw [ite_eq_right two, ite_eq_left (by omega)] at next
  go_run
  have limit : (18446744073709551615#64 >>> 32).toNat = 2 ^ 32 - 1 := by decide
  rw [limit, ite_eq_right (by rw [value]; omega)]
  go_run 172
  exact next _ (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
    (by simp only [↓readPut])

set_option maxRecDepth 65536 in
/-- The first call of Transactions. -/
theorem leads_newTransactions (rt : Runtime G) (types : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 72#64, 32)] [] (G.deep + 104)
      (G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (few : b.txs.val.length ≤ 2 ^ 20) (at_ : NewBlockAt G S m (r 10) b) :
    Leads G.p G.lib ⟨btcdRV64BlockTransactionsBase, r, m⟩
      (Returned G ⟨btcdRV64BlockTransactionsBase, r, m⟩ [(r 2 + 8#64, 8), (r 10 + 72#64, 32)]
        (G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee) fun q heap =>
          ∃ d bs, q 10 = d ∧ q 11 = BitVec.ofNat 64 b.txs.val.length ∧
            q 12 = BitVec.ofNat 64 b.txs.val.length ∧
            NewList G S m heap (r 10) d bs b.txs.val) := by
  have flag := rt.flag
  obtain ⟨shown, cells, own, msg, raw, empty, unset⟩ := at_
  have shown' := msg.shown
  have own' := msg.own
  have count := msg.count.len
  unfold Given.data at count own' shown'
  simp only [BitVec.add_assoc, addLiterals] at count
  go_start 88
  go_run
  go_call rt.makeSlice _ _ _ 8 b.txs.val.length b.txs.val.length 8 with p older ⟨fresh, array, zeros⟩
  · exact types.txPointer.own
  · exact types.txPointer.read 0 8 8 (by decide)
  go_run
  go_meet 0x2b76d0 [6, 10] with q heap
  go_run 126
  refine leads_countWidth code few (by simp only [↓readPut]) fun v top thread at10 at5 => ?_
  replace top : v 2 = r 2 + 18446744073709551528#64 :=
    top.trans (by simp only [↓readPut])
  replace thread : v 27 = G.thread := thread.trans (by simp only [↓readPut])
  replace at10 : v 10 = r 10 := at10.trans (by simp only [↓readPut])
  go_run 216
  have cost : G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee -
      (G.fee + 2 * (8 * b.txs.val.length)) = b.txs.val.length * G.fee := by omega
  rw [cost] at now
  have held := now.stores (m' := storeLE 8 (storeLE 8 heap (r 10 + 72#64) (p 10))
    (r 2 + 18446744073709551584#64) (BitVec.ofNat 64 b.txs.val.length)) (by region)
  have off : Off G (p 10, 8 * b.txs.val.length) := 
    (now.made _ List.mem_cons_self).off now.first (List.forall_mem_nil _)
  have restart := held.keep (K := [])
    (w' := [(r 2 + 18446744073709551528#64, 88), (r 2 + 18446744073709551528#64 + 96#64, 8),
      (r 10 + 72#64, 32), (p 10, 8 * b.txs.val.length)])
    (l' := [(r 2 + 18446744073709551528#64, 88), (r 2 + 18446744073709551528#64 + 96#64, 8),
      (r 10 + 72#64, 32), (p 10, 8 * b.txs.val.length)])
    (List.forall_mem_nil _) (by region) (by region) (fun _ _ => List.forall_mem_nil _)
  have room : ListRoom G r (r 2) (r 2 + 18446744073709551528#64) (r 10) := {
    frame := frame
    spill := by region
    cells := cells
    apart := by region
    apart' := by region
    top := by simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
    high := ready.stack.high
    base := rfl
    link := link
    thread := ready.thread }
  refine (leads_listLoop (entry := btcdRV64BlockTransactionsBase) (d := p 10) rt types room few
    shown own msg raw b.txs.val [] rfl _ (extends_keep held.world.still) _ _ (p 10) jumps code sizes
    restart array (by region) off (by simp only [↓readPut]) (by simp only [↓readPut])
    (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
    (by simp only [↓readPut]; rfl) (fun _ => ?_) (by simp only [readMemory])
    (by simp only [readMemory]) (by simp only [readMemory])
    (by simp only [readMemory]) (by simp only [readMemory])
    (by simp only [readMemory]) (by simp only [List.length_nil]; exact BitVec.add_zero _)
    (fun j lt => ?_)).mono fun t back => held.onward (by region) back fun out => ?_
  · simp only [↓readPut, txPlace, List.map_nil, List.sum_nil, Nat.add_zero]
    rw [Nat.add_comm, BitVec.ofNat_add]
  · simp only [readMemory]
  · obtain ⟨ptr, len, cap, ptr', len', cap', flag, bs, boxes⟩ := out
    have new := held.made _ List.mem_cons_self
    exact ⟨p 10, bs, ptr, len, cap, {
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

end BtcLean.Impl.ISA.RV64.Chain
