import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheLost
import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentCopy

/-!
  # Appending a spent coin in btcd's coin cache on RV64

  Checked claims:
  * `leads_cacheSpentPush`: `(*utxoCache).addTxIn` appends the coin to the slice of spent coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S S' : Given} {r : Nat → Word} {m start heap : Memory} {N room : Nat}
  {a h d x v : Word} {hs ws new : List (Word × Nat)} {post : State → Prop} {depth k cost : Nat}
  {e : CoinEntry} {l : List Coin} {u : Nat → Word}

/-- The address of the last of `c + 1` spent coins. It is stated by itself, because `bv_decide`
must not see the code images of the caller. -/
private theorem last_slot (d c : Word) :
    d + (40#64 * (c + 1#64) + 18446744073709551576#64) = d + 40#64 * c := by
  bv_decide

/-- The slots of the frame and the arguments that stay when `addTxIn` appends the coin. -/
abbrev cacheSpendSlots (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551392#64, 8), (x + 8#64, 24), (x + 18446744073709551592#64, 8),
    (v + 88#64, 8)]

set_option maxRecDepth 65536 in
/-- The copy of the coin from the stack into the array. -/
private theorem leads_cacheSpentCopy (code : Linked G.p BtcdCacheRV64.image heap)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (now : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64) depth
      (cacheSpendHolds (u 2) v) (cacheSpendHolds (u 2) v) new k heap)
    (pool : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
      (cacheSpendHolds (u 2) v) (hs ++ [(h, 24), (d, 40 * N)]) heap)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)])
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (_ : Away (u 2 + 18446744073709551392#64, 224) [(u 2 + 8#64, 24), (v + 88#64, 8)])
    (slice : SpentSlice G S' m h d l (room + 1) N)
    (coin : SpentOutAt G S' heap (u 2 + 18446744073709551544#64) e.coin)
    (data : readLE heap h 8 = d)
    (len : readLE heap (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1))
    (cap : readLE heap (h + 16#64) 8 = BitVec.ofNat 64 N) (before : Same (d, 40 * N) m heap)
    (bytes : ∀ s ∈ hs, Same s m heap) (slots : ∀ s ∈ cacheSpendSlots (u 2) v, Same s m heap)
    (saved : readLE heap (u 2 + 18446744073709551592#64) 8 = a)
    (top : r 2 = u 2 + 18446744073709551392#64) (thread : r 27 = G.thread)
    (at11 : r 11 = d + BitVec.ofNat 64 (40 * l.length))
    (at12 : r 12 = u 2 + 18446744073709551544#64)
    (next : ∀ q last, q 2 = u 2 + 18446744073709551392#64 → q 27 = G.thread → q 5 = a →
      Linked G.p BtcdCacheRV64.image last → Linked G.p BtcdJumpsRV64.image last →
      Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64) depth
        (cacheSpendHolds (u 2) v) (cacheSpendHolds (u 2) v) new k last →
      Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
        (cacheSpendHolds (u 2) v) (hs ++ [(h, 24), (d, 40 * N)]) last →
      (∀ s ∈ hs, Same s m last) → SpentSlice G S' last h d (l ++ [e.coin]) room N →
      (∀ s ∈ cacheSpendSlots (u 2) v, Same s m last) →
      Leads G.p G.lib ⟨0x2f5832#64, q, last⟩ post) :
    Leads G.p G.lib ⟨0x2f5808#64, r, heap⟩ post := by
  delta cacheSpendHolds cacheSpendSlots at *
  have still := now.world.still
  have skirts := now.skirts
  have cells := slice.cells
  have apart := slice.apart
  have small := slice.small
  have space := slice.room
  have clear : Away (d, 40 * N) _ := pool.away _ (List.mem_append_right _ (.tail _ (.head _)))
  have clear' : Away (h, 24) _ := pool.away _ (List.mem_append_right _ (.head _))
  have part : Part (d + BitVec.ofNat 64 (40 * l.length), 40) (d, 40 * N) :=
    spent_part (by omega) small
  have own := spent_owned (i := l.length) (by omega) small cells
  have push := fun mem => slice.push (heap := mem) (c := e.coin)
  generalize d + BitVec.ofNat 64 (40 * l.length) = y at *
  have clear₁ : Away (y, 40) [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 24),
      (v + 88#64, 8)] := fun s mem => apart_parts (clear s mem) part .refl
  have clear₂ : Apart (h, 24) (y, 40) := apart_parts apart .refl part
  go_run 0x1ba
  refine leads_name (fun last => Changes [(y, 40)] heap last ∧
    Copy heap last y (u 2 + 18446744073709551544#64) 40 ∧ Linked G.p BtcdCacheRV64.image last ∧
    Linked G.p BtcdJumpsRV64.image last)
    ⟨by region, copy_words (n := 5) fun j lt => ?_, code, jumps⟩ ?_
  · interval_cases j <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory]
  clear code jumps
  intro last ⟨stores, copy, code, jumps⟩
  have writes : Changes [(d, 40 * N)] heap last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same : ∀ s, Apart s (y, 40) → Same s heap last := fun s off => same_off stores
    (away_cons off away_nil)
  obtain ⟨now, pools⟩ := now.commit pool (writes.mono (by simp))
  have head : Same (h, 24) heap last := same _ clear₂
  refine next _ last (by simp only [↓readPut]) (by simp only [↓readPut])
    (by simp only [↓readPut]) code jumps now pools
    (fun s one => same_trans (bytes s one) (same s ?_))
    (push last ((head.read (by region)).trans data) ((head.read (by region)).trans len)
      ((head.read (by region)).trans cap) (fun s one off => ?_) (coin.copy copy))
    fun s one => same_trans (slots s one) (same s ?_)
  · exact apart_parts (far s one _ (.tail _ (.head _))) .refl part
  · exact fun z hit => (same s off z hit).trans (before z (one z hit))
  · revert s
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> region

set_option maxRecDepth 65536 in
/-- The entry is at `a`, and the slice header is at `h`. -/
theorem leads_cacheSpentPush (rt : Runtime G)
    (type : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdCacheRV64.image m)
    (now : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64) depth
      (cacheSpendHolds (u 2) v) (cacheSpendHolds (u 2) v) new k m)
    (pool : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
      (cacheSpendHolds (u 2) v) hs m)
    (other : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
      (cacheSpendHolds (u 2) v) [(h, 24), (d, 40 * N)] m)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)]) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (_ : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (away : Away (u 2 + 18446744073709551392#64, 224) [(u 2 + 8#64, 24), (v + 88#64, 8)])
    (mem : (a, 40) ∈ hs) (entry : CoinEntryAt G S' m a e)
    (slice : SpentSlice G S' m h d l (room + 1) N)
    (top : r 2 = u 2 + 18446744073709551392#64) (thread : r 27 = G.thread) (at5 : r 5 = a)
    (at6 : r 6 = h) (saved : readLE m (u 2 + 18446744073709551592#64) 8 = a)
    (_ : readLE m (u 2 + 24#64) 8 = h)
    (next : ∀ q last, q 2 = u 2 + 18446744073709551392#64 → q 27 = G.thread → q 5 = a →
      Linked G.p BtcdCacheRV64.image last → Linked G.p BtcdJumpsRV64.image last →
      Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64) depth
        (cacheSpendHolds (u 2) v) (cacheSpendHolds (u 2) v) new k last →
      Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
        (cacheSpendHolds (u 2) v) (hs ++ [(h, 24), (d, 40 * N)]) last →
      (∀ s ∈ hs, Same s m last) → SpentSlice G S' last h d (l ++ [e.coin]) room N →
      (∀ s ∈ cacheSpendSlots (u 2) v, Same s m last) →
      Leads G.p G.lib ⟨0x2f5832#64, q, last⟩ post) :
    Leads G.p G.lib ⟨0x2f5740#64, r, m⟩ post := by
  delta cacheSpendHolds cacheSpendSlots at *
  have flag := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  have cells := entry.cells
  have head := slice.head
  have clear := pool.away _ mem
  have clear' := other.away _ (.head _)
  have clear₁ := far _ mem
  have small := slice.small
  have space := slice.room
  have data := slice.data
  have len := slice.len
  have cap := slice.cap
  go_run
  have more : (BitVec.ofNat 64 l.length + 1#64).toNat ≤ (BitVec.ofNat 64 N).toNat := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left more, ← BitVec.ofNat_add]
  go_run 0x160
  refine leads_name (fun mid => Changes [(u 2 + 18446744073709551544#64, 40), (h + 8#64, 8)] m
    mid ∧ SpentOutAt G S' mid (u 2 + 18446744073709551544#64) e.coin ∧
    (readLE mid h 8 = d ∧ readLE mid (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1) ∧
      readLE mid (h + 16#64) 8 = BitVec.ofNat 64 N) ∧
    Linked G.p BtcdJumpsRV64.image mid ∧ Linked G.p BtcdCacheRV64.image mid)
    ⟨by region, ⟨?_, ?_, ?_, ?_, ?_, entry.low, ?_⟩, ⟨?_, ?_, ?_⟩, jumps, code⟩ ?_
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
  clear jumps code
  intro mid ⟨stores, coin, ⟨data, len, cap⟩, jumps, code⟩
  have writes : Changes [(u 2 + 18446744073709551392#64, 224), (h, 24)] m mid := by region
  have bytes : ∀ s ∈ hs, Same s m mid := fun s one => same_off writes
    (away_cons (pool.away s one _ (.head _)) (away_cons (far s one _ (.head _)) away_nil))
  have before : Same (d, 40 * N) m mid := same_off writes
    (away_cons (other.away _ (.tail _ (.head _)) _ (.head _)) (away_cons slice.apart.symm away_nil))
  have slots : ∀ s ∈ cacheSpendSlots (u 2) v, Same s m mid := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> region
  obtain ⟨now, pools⟩ := now.commit (pool.join other) (writes.mono (by simp))
  have still := now.world.still
  have cells' := slice.cells
  have apart := slice.apart
  have clear₂ := other.away _ (.tail _ (.head _))
  have at_ : d + (40#64 * BitVec.ofNat 64 (l.length + 1) + 18446744073709551576#64) =
      d + BitVec.ofNat 64 (40 * l.length) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul]
    exact last_slot d _
  have part : Part (d + BitVec.ofNat 64 (40 * l.length), 40) (d, 40 * N) :=
    spent_part (by omega) small
  have own := spent_owned (i := l.length) (by omega) small slice.cells
  have type_ : Within S.I (0x543220#64, 48) := type.own
  have size : readLE S.start 0x543220#64 8 = 40#64 := type.read 0 8 40 (by decide)
  have saved₁ : readLE mid (u 2 + 18446744073709551592#64) 8 = a :=
    ((slots (u 2 + 18446744073709551592#64, 8) (by simp)).read (by region)).trans saved
  go_run
  rw [at_]
  refine leads_branch (fun off => ?_) fun on => ?_
  · refine leads_cacheSpentCopy code jumps now pools far frame away slice coin data len cap
      before bytes slots saved₁ ?_ ?_ ?_ ?_ next
    all_goals simp only [↓readPut]
  · go_run
    refine leads_moveInto rt now pools (s := (d, 40 * N)) (n := 40) (by simp) ?part ?own ?size
      (by decide) ?shown ?shown' ?stores ?link ?top ?thread deep ?sub ?use ?inner ?value ?far ?next
    case part => simpa only [↓readPut] using part
    case next =>
      clear pools
      go_next q heap ⟨pools, bytes'⟩
      go_run 0x190
      have head : Same (h, 24) mid heap := bytes' _ (by simp)
      refine leads_cacheSpentCopy code jumps now pools far frame away slice (coin.same (by region))
        ((head.read (by region)).trans data) ((head.read (by region)).trans len)
        ((head.read (by region)).trans cap) (same_trans before (bytes' _ (by simp)))
        (fun s one => same_trans (bytes s one) (bytes' s (List.mem_append_left _ one)))
        (fun s one => same_trans (slots s one) ?_) ?_ ?_ ?_ ?_ ?_ next
      · revert s
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> region
      · simp only [readMemory]
      all_goals simp only [↓readPut]
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
