import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentCopy

/-!
  # Appending a spent coin of btcd on RV64

  Checked claims:
  * `leads_spentPush`: `connectTransaction` appends a coin to the slice of spent coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start heap : Memory}
  {t : CoinTable} {n N height : Nat} {p sp a h d x v : Word} {hs ks ws w new : List (Word × Nat)}
  {A : Activation} {post : State → Prop} {depth k : Nat} {e : CoinEntry} {l : List Coin}

set_option maxRecDepth 65536 in
/-- The entry is at `a`, and the slice header is at `h`. -/
theorem leads_spentPush (rt : Runtime G)
    (type : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdCoinsRV64.image m)
    (now : Now G S A (x + 18446744073709551432#64) depth (connectTxWrites x) (connectTxHolds x v)
      new k m)
    (pool : Pool G S A (x + 18446744073709551432#64) (connectTxHolds x v) hs m)
    (other : Pool G S A (x + 18446744073709551432#64) (connectTxHolds x v) [(h, 24), (d, 40 * N)] m)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)]) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551432#64, 184))
    (args : Owned G.p.readable G.p.writable 8 (x + 8#64, 32))
    (away : Away (x + 18446744073709551432#64, 184) [(x + 8#64, 32), (v, 8)])
    (_ : Away (x + 8#64, 32) [(v, 8)]) (mem : (a, 40) ∈ hs)
    (entry : CoinEntryAt G S m a e) (slice : SpentSlice G S m h d l (n + 1) N)
    (top : r 2 = x + 18446744073709551432#64) (thread : r 27 = G.thread) (at5 : r 5 = a)
    (at6 : r 6 = h) (saved : readLE m (x + 32#64) 8 = h) :
    Leads G.p G.lib ⟨0x2f7df6#64, r, m⟩ fun t => t.pc = 0x2f7eec#64 ∧
      SpentPushed G S A x v depth new hs k h d (l ++ [e.coin]) n N m a t.regs t.mem := by
  delta connectTxWrites connectTxHolds at *
  have flag := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  have cells := entry.cells
  have head := slice.head
  have clear := pool.away _ mem
  have clear' := other.away _ (.head _)
  have clear₁ := far _ mem
  have small := slice.small
  have room := slice.room
  have data := slice.data
  have len := slice.len
  have cap := slice.cap
  go_run
  have more : (BitVec.ofNat 64 l.length + 1#64).toNat ≤ (BitVec.ofNat 64 N).toNat := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left more, ← BitVec.ofNat_add]
  go_run 0x1a0
  refine leads_name (fun mid => Changes [(x + 18446744073709551536#64, 48), (h + 8#64, 8)] m mid ∧
    SpentOutAt G S mid (x + 18446744073709551536#64) e.coin ∧
    (readLE mid h 8 = d ∧ readLE mid (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1) ∧
      readLE mid (h + 16#64) 8 = BitVec.ofNat 64 N) ∧
    Linked G.p BtcdJumpsRV64.image mid ∧ Linked G.p BtcdCoinsRV64.image mid ∧
    readLE mid (x + 18446744073709551576#64) 8 = a)
    ⟨by region, ⟨?_, ?_, ?_, ?_, ?_, entry.low, ?_⟩, ⟨?_, ?_, ?_⟩, jumps, code, ?_⟩ ?_
  · simp only [readMemory]
    exact entry.amount
  · simp only [readMemory]
    exact entry.script
  · simp only [readMemory]
    exact entry.len
  · simp only [readMemory]
    exact entry.room
  · simp only [readMemory]
    rw [entry.height, signed_height entry.low]
    exact height_stored entry.low
  · simp only [readMemory]
    rw [entry.flags, flag_stored]
    simp only [flag_first]
    split <;> rfl
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  clear jumps code
  intro mid ⟨stores, coin, ⟨data, len, cap⟩, jumps, code, slot⟩
  have writes : Changes [(x + 18446744073709551432#64, 184), (h, 24)] m mid := by region
  have bytes : ∀ s ∈ hs, Same s m mid := fun s one => same_off writes
    (away_cons (pool.away s one _ (.head _)) (away_cons (far s one _ (.head _)) away_nil))
  have before : Same (d, 40 * N) m mid := same_off writes
    (away_cons (other.away _ (.tail _ (.head _)) _ (.head _)) (away_cons slice.apart.symm away_nil))
  have slots : ∀ s ∈ connectTxSlots x v, Same s m mid := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> region
  obtain ⟨now, pools⟩ := now.commit (pool.join other) (writes.mono (by simp))
  have still := now.world.still
  have cells' := slice.cells
  have apart := slice.apart
  have clear₂ := other.away _ (.tail _ (.head _))
  have at_ : d + (40#64 * BitVec.ofNat 64 (l.length + 1) + 18446744073709551576#64) =
      d + BitVec.ofNat 64 (40 * l.length) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 l.length = c
    bv_decide
  have part : Part (d + BitVec.ofNat 64 (40 * l.length), 40) (d, 40 * N) :=
    spent_part (by omega) small
  have own := spent_owned (i := l.length) (by omega) small slice.cells
  have type_ : Within S.I (0x543220#64, 48) := type.own
  have size : readLE S.start 0x543220#64 8 = 40#64 := type.read 0 8 40 (by decide)
  go_run
  rw [at_]
  refine leads_branch (fun off => ?_) fun on => ?_
  · refine leads_spentCopy code now pools far frame away slice coin data len cap before bytes slots
      slot ?_ ?_ ?_ ?_ ?_
    all_goals simp only [↓readPut]
  · go_run
    refine leads_moveInto rt now pools (s := (d, 40 * N)) (n := 40) (by simp) ?part ?own ?size
      (by decide) ?shown ?shown' ?stores ?link ?top ?thread deep ?sub ?use ?inner ?value ?far ?next
    case part => simpa only [↓readPut] using part
    case next =>
      clear pools
      go_next q heap ⟨pools, bytes'⟩
      go_run 0x1d2
      have head : Same (h, 24) mid heap := bytes' _ (by simp)
      refine leads_spentCopy code now pools far frame away slice (coin.same (by region))
        ((head.read (by region)).trans data) ((head.read (by region)).trans len)
        ((head.read (by region)).trans cap) (same_trans before (bytes' _ (by simp)))
        (fun s one => same_trans (bytes s one) (bytes' s (List.mem_append_left _ one)))
        (fun s one => same_trans (slots s one) ?_) ?_ ?_ ?_ ?_ ?_ ?_
      · revert s
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> region
      · simp only [readMemory]
      all_goals simp only [↓readPut]
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
