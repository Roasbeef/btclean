import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpentPush
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheLost
import BtcLean.Impl.ISA.X86.Chain.BtcdSpentPush

/-!
  # Appending a spent coin in btcd's coin cache on x86-64

  Checked claims:
  * `leads_cacheSpentPush`: `(*utxoCache).addTxIn` appends the coin to the slice of spent coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinEntryAt Constant Given Now Pool SpentOutAt SpentSlice copy_halves
  same_off same_trans spent_owned spent_part)
open BtcLean.Impl.ISA.RV64.Chain (height_stored)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S S' : Given} {r u : Nat → Word} {m start heap : Memory} {N room : Nat}
  {a h d v : Word} {es hs ws new : List (Word × Nat)} {depth k cost R : Nat}
  {e : CoinEntry} {l : List Coin} {g : Flags} {fs : Word} {post : State → Prop}

/-- The slots of the frame and the arguments that stay when `addTxIn` appends the coin. -/
abbrev cacheSpendSlots (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551584#64, 8), (x + 8#64, 24), (v + 88#64, 8)]

set_option maxRecDepth 65536 in
/-- The copy of the coin from the stack into the array. -/
private theorem leads_cacheSpentCopy (code : Linked G.p BtcdCacheAMD64.image heap)
    (ready : Ready G S u start [(u 4 + 8#64, 24), (v + 88#64, 8)] es R cost)
    (big : 224 ≤ R) (mid : Midway G 216 u start r heap)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64) depth
      (cacheSpendWrites (u 4) v) (cacheSpendHolds (u 4) v) new k heap)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) (hs ++ [(h, 24), (d, 40 * N)]) heap)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)])
    (slice : SpentSlice G.base S' m h d l (room + 1) N)
    (coin : SpentOutAt G.base S' heap (u 4 + 18446744073709551536#64) e.coin)
    (data : readLE heap h 8 = d)
    (len : readLE heap (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1))
    (cap : readLE heap (h + 16#64) 8 = BitVec.ofNat 64 N) (before : Same (d, 40 * N) m heap)
    (bytes : ∀ s ∈ hs, Same s m heap) (slots : ∀ s ∈ cacheSpendSlots (u 4) v, Same s m heap)
    (at2 : r 2 = a) (at3 : r 3 = d + BitVec.ofNat 64 (40 * l.length))
    (at1 : r 1 = u 4 + 18446744073709551536#64)
    (next : ∀ q g' last, q 2 = a → Midway G 216 u start q last →
      Linked G.p BtcdCacheAMD64.image last →
      Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64) depth
        (cacheSpendWrites (u 4) v) (cacheSpendHolds (u 4) v) new k last →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
        (cacheSpendHolds (u 4) v) (hs ++ [(h, 24), (d, 40 * N)]) last →
      (∀ s ∈ hs, Same s m last) → SpentSlice G.base S' last h d (l ++ [e.coin]) room N →
      (∀ s ∈ cacheSpendSlots (u 4) v, Same s m last) →
      Leads G.p G.lib ⟨0x7bdc59#64, q, g', last, fs⟩ post) :
    Leads G.p G.lib ⟨0x7bdc3d#64, r, g, heap, fs⟩ post := by
  delta cacheSpendWrites cacheSpendHolds cacheSpendSlots at *
  xgo_resume 216
  have sides : Away (u 4 + 18446744073709551392#64, 224)
      [(u 4 + 8#64, 24), (v + 88#64, 8), (u 4, 8)] :=
    fun t mem => away t (List.mem_append_left es mem)
  have cells : Owned (reads G.p) (writes G.p) 8 _ := slice.cells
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
  have clear₁ : Away (y, 40) [(u 4 + 18446744073709551392#64, 224), (u 4 + 8#64, 24),
      (v + 88#64, 8), (u 4, 8)] := fun s mem => apart_parts (clear s mem) part .refl
  have clear₂ : Apart (h, 24) (y, 40) := apart_parts apart .refl part
  xgo_run 473
  refine leads_name (fun last => Changes [(y, 40)] heap last ∧
    Copy heap last y (u 4 + 18446744073709551536#64) 40 ∧
    Linked G.p BtcdCacheAMD64.image last) ⟨by region, by copy_halves 10, code⟩ ?_
  clear code
  intro last ⟨stores, copy, code⟩
  have writes : Changes [(d, 40 * N)] heap last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same : ∀ s, Apart s (y, 40) → Same s heap last := fun s off => same_off stores
    (away_cons off away_nil)
  obtain ⟨now, pools⟩ := now.commit pool (writes.mono (by simp))
  have head : Same (h, 24) heap last := same _ clear₂
  refine next _ _ last (by simp only [↓readPut]) (by xgo_midway) code now pools
    (fun s one => same_trans (bytes s one) (same s ?_))
    (push last ((head.read (by region)).trans data) ((head.read (by region)).trans len)
      ((head.read (by region)).trans cap) (fun s one off => ?_) (coin.copy copy))
    fun s one => same_trans (slots s one) (same s ?_)
  · exact apart_parts (far s one _ (.tail _ (.head _))) .refl part
  · exact fun z hit => (same s off z hit).trans (before z (one z hit))
  · revert s
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> region

set_option maxRecDepth 65536 in
/-- The entry is at `a`, and the slice header is at `h`. -/
theorem leads_cacheSpentPush (rt : Runtime G)
    (type : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (code : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 24), (v + 88#64, 8)] es R cost)
    (big : 224 ≤ R) (mid : Midway G 216 u start r m)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64) depth
      (cacheSpendWrites (u 4) v) (cacheSpendHolds (u 4) v) new k m)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) hs m)
    (other : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) [(h, 24), (d, 40 * N)] m)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)]) (deep : G.deep ≤ depth)
    (_ : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (mem : (a, 40) ∈ hs) (entry : CoinEntryAt G.base S' m a e)
    (slice : SpentSlice G.base S' m h d l (room + 1) N)
    (at2 : r 2 = a) (at8 : r 8 = h) (saved : readLE m (u 4 + 18446744073709551584#64) 8 = a)
    (header : readLE m (u 4 + 24#64) 8 = h)
    (next : ∀ q g' last, q 2 = a → Midway G 216 u start q last →
      Linked G.p BtcdCacheAMD64.image last →
      Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64) depth
        (cacheSpendWrites (u 4) v) (cacheSpendHolds (u 4) v) new k last →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
        (cacheSpendHolds (u 4) v) (hs ++ [(h, 24), (d, 40 * N)]) last →
      (∀ s ∈ hs, Same s m last) → SpentSlice G.base S' last h d (l ++ [e.coin]) room N →
      (∀ s ∈ cacheSpendSlots (u 4) v, Same s m last) →
      Leads G.p G.lib ⟨0x7bdc59#64, q, g', last, fs⟩ post) :
    Leads G.p G.lib ⟨0x7bdb2f#64, r, g, m, fs⟩ post := by
  delta cacheSpendWrites cacheSpendHolds cacheSpendSlots at *
  have flag := rt.flag
  have ready' := ready
  xgo_resume 216
  have sides : Away (u 4 + 18446744073709551392#64, 224)
      [(u 4 + 8#64, 24), (v + 88#64, 8), (u 4, 8)] :=
    fun t mem => away t (List.mem_append_left es mem)
  have cells : Owned (reads G.p) (writes G.p) 8 _ := entry.cells
  have head : Owned (reads G.p) (writes G.p) 8 _ := slice.head
  have clear := pool.away _ mem
  have clear' := other.away _ (.head _)
  have clear₁ := far _ mem
  have small := slice.small
  have space := slice.room
  have data := slice.data
  have len := slice.len
  have cap := slice.cap
  xgo_run
  have more : (BitVec.ofNat 64 l.length + 1#64).toNat ≤ (BitVec.ofNat 64 N).toNat := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left more, ← BitVec.ofNat_add]
  xgo_run 387
  refine leads_name (fun mid => Changes [(u 4 + 18446744073709551536#64, 40), (h + 8#64, 8)] m
    mid ∧ SpentOutAt G.base S' mid (u 4 + 18446744073709551536#64) e.coin ∧
    (readLE mid h 8 = d ∧ readLE mid (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1) ∧
      readLE mid (h + 16#64) 8 = BitVec.ofNat 64 N) ∧
    Linked G.p BtcdCacheAMD64.image mid ∧ readLE mid (u 4 + 18446744073709551584#64) 8 = a)
    ⟨by region, ⟨?_, ?_, ?_, ?_, ?_, entry.low, ?_⟩, ⟨?_, ?_, ?_⟩, code, ?_⟩ ?_
  · simp only [readMemory]
    exact entry.amount
  · simp only [readMemory]
    exact entry.script
  · simp only [readMemory]
    exact entry.len
  · simp only [readMemory]
    exact entry.room
  · simp only [readMemory]
    rw [entry.height]
    exact height_stored entry.low
  · simp only [readMemory]
    rw [entry.flags]
    exact flag_first e
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  clear code
  intro mid' ⟨stores, coin, ⟨data, len, cap⟩, code, slot⟩
  have changed : Changes [(u 4 + 18446744073709551392#64, 224), (h, 24)] m mid' := by region
  have bytes : ∀ s ∈ hs, Same s m mid' := fun s one => same_off changed
    (away_cons (pool.away s one _ (.head _)) (away_cons (far s one _ (.head _)) away_nil))
  have before : Same (d, 40 * N) m mid' := same_off changed
    (away_cons (other.away _ (.tail _ (.head _)) _ (.head _)) (away_cons slice.apart.symm away_nil))
  have slots : ∀ s ∈ cacheSpendSlots (u 4) v, Same s m mid' := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> region
  have back' : readLE mid' (u 4) 8 = readLE start (u 4) 8 := by
    rw [← back]
    simp only [readMemory]
  have saved' : readLE mid' (u 4 + 18446744073709551608#64) 8 = u 5 := by
    rw [← saved]
    simp only [readMemory]
  obtain ⟨now, pools⟩ := now.commit (pool.join other) (changed.mono (by simp))
  have still := now.world.still
  have cells' : Owned (reads G.p) (writes G.p) 8 _ := slice.cells
  have apart := slice.apart
  have clear₂ := other.away _ (.tail _ (.head _))
  have part : Part (d + BitVec.ofNat 64 (40 * l.length), 40) (d, 40 * N) :=
    spent_part (by omega) small
  have own : Owned (reads G.p) (writes G.p) 8 _ :=
    spent_owned (i := l.length) (by omega) small slice.cells
  have type_ : Within S.I (0xa595c0#64, 48) := type.own
  have size : readLE S.start 0xa595c0#64 8 = 40#64 := type.read 0 8 40 (by decide)
  have at_ : d + ((BitVec.ofNat 64 (l.length + 1) + BitVec.ofNat 64 (l.length + 1) <<< 2) <<< 3 +
      18446744073709551576#64) = d + BitVec.ofNat 64 (40 * l.length) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 l.length = c
    bv_decide
  rw [at_]
  xgo_run
  refine leads_branch (fun off => ?_) fun on => ?_
  · refine leads_cacheSpentCopy code ready' big (by xgo_midway) now pools far slice coin data len
      cap before bytes slots ?_ ?_ ?_ next
    all_goals simp only [↓readPut]
  · xgo_run
    refine leads_moveInto rt now pools (s := (d, 40 * N)) (n := 40) (by simp) ?inside ?_ ?_
      (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ ?_ ?onward
    case inside => simpa only [↓readPut] using part
    case onward =>
      clear pools
      xgo_next q heap ⟨pools, bytes'⟩
      xgo_run 445
      have head : Same (h, 24) mid' heap := bytes' _ (by simp)
      refine leads_cacheSpentCopy code ready' big (by xgo_midway) now pools far slice
        (coin.same (by region)) ((head.read (by region)).trans data)
        ((head.read (by region)).trans len) ((head.read (by region)).trans cap)
        (same_trans before (bytes' _ (by simp)))
        (fun s one => same_trans (bytes s one) (bytes' s (List.mem_append_left _ one)))
        (fun s one => same_trans (slots s one) ?_) ?_ ?_ ?_ next
      · revert s
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_⟩ <;> region
      all_goals simp only [↓readPut]
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
