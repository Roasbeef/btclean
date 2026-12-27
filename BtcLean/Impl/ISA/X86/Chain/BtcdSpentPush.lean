import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentPush
import BtcLean.Impl.ISA.X86.Chain.BtcdSpentCopy

/-!
  # Appending a spent coin of btcd on x86-64

  Checked claims:
  * `leads_spentPush`: `connectTransaction` appends a coin to the slice of spent coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinEntryAt Constant Given Now Pool SpentOutAt SpentSlice flagByte
  same_off same_trans spent_owned spent_part)
open BtcLean.Impl.ISA.RV64.Chain (connectTxWrites height_stored)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory}
  {n N : Nat} {a h d : Word} {hs ws new : List (Word × Nat)} {depth k D cost : Nat}
  {e : CoinEntry} {l : List Coin} {g : Flags} {fs : Word}

/-- The coinbase flag of an entry, as a byte. -/
theorem flag_first (e : CoinEntry) : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
    (if BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&& 1#8 = 0#8 then 0#8 else 1#8) >>> 0)) =
    if e.coin.provenance.coinbase then 1#64 else 0#64 := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

set_option maxRecDepth 65536 in
/-- The entry is at `a`, and the slice header is at `h`. -/
theorem leads_spentPush (rt : Runtime G)
    (type : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (code : Linked G.p BtcdCoinsAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 0, 8)] (G.deep + D) cost) (big : 184 ≤ D)
    (mid : Midway G 176 u start r m)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64) depth
      (connectTxWrites (u 4)) (connectTxHolds (u 4) (u 0)) new k m)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
      (connectTxHolds (u 4) (u 0)) hs m)
    (other : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
      (connectTxHolds (u 4) (u 0)) [(h, 24), (d, 40 * N)] m)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)]) (deep : G.deep ≤ depth)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32)) (mem : (a, 40) ∈ hs)
    (entry : CoinEntryAt G.base S m a e) (slice : SpentSlice G.base S m h d l (n + 1) N)
    (at2 : r 2 = a) (at8 : r 8 = h) (list : readLE m (u 4 + 32#64) 8 = h) :
    Leads G.p G.lib ⟨0x7bfd2b#64, r, g, m, fs⟩ fun t => t.pc = 0x7bfe4a#64 ∧ t.fsBase = fs ∧
      SpentPushed G S u start ws cost depth new hs k h d (l ++ [e.coin]) n N m a t.regs t.mem := by
  delta connectTxWrites connectTxHolds at *
  have flag := rt.flag
  have ready' := ready
  xgo_resume 176
  have cells : Owned (reads G.p) (writes G.p) 8 _ := entry.cells
  have head : Owned (reads G.p) (writes G.p) 8 _ := slice.head
  have clear := pool.away _ mem
  have clear' := other.away _ (.head _)
  have clear₁ := far _ mem
  have small := slice.small
  have room := slice.room
  have data := slice.data
  have len := slice.len
  have cap := slice.cap
  xgo_run
  have more : (BitVec.ofNat 64 l.length + 1#64).toNat ≤ (BitVec.ofNat 64 N).toNat := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left more, ← BitVec.ofNat_add]
  xgo_run 532
  refine leads_name (fun mid => Changes [(u 4 + 18446744073709551528#64, 48), (h + 8#64, 8)] m mid ∧
    SpentOutAt G.base S mid (u 4 + 18446744073709551528#64) e.coin ∧
    (readLE mid h 8 = d ∧ readLE mid (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1) ∧
      readLE mid (h + 16#64) 8 = BitVec.ofNat 64 N) ∧
    Linked G.p BtcdCoinsAMD64.image mid ∧ readLE mid (u 4 + 18446744073709551568#64) 8 = a)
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
  have changed : Changes [(u 4 + 18446744073709551432#64, 184), (h, 24)] m mid' := by region
  have bytes : ∀ s ∈ hs, Same s m mid' := fun s one => same_off changed
    (away_cons (pool.away s one _ (.head _)) (away_cons (far s one _ (.head _)) away_nil))
  have before : Same (d, 40 * N) m mid' := same_off changed
    (away_cons (other.away _ (.tail _ (.head _)) _ (.head _)) (away_cons slice.apart.symm away_nil))
  have slots : ∀ s ∈ connectTxSlots (u 4) (u 0), Same s m mid' := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> region
  have list' : readLE mid' (u 4 + 32#64) 8 = h := by simp only [readMemory]
  have back' : readLE mid' (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
  have saved' : readLE mid' (u 4 + 18446744073709551608#64) 8 = u 5 := by simp only [readMemory]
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
  · refine leads_spentCopy code ready' big (by xgo_midway) now pools far slice coin data len cap
      before bytes slots ?_ ?_ ?_ ?_
    all_goals simp only [↓readPut]
  · xgo_run
    refine leads_moveInto rt now pools (s := (d, 40 * N)) (n := 40) (by simp) ?inside ?_ ?_
      (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ ?_ ?onward
    case inside => simpa only [↓readPut] using part
    case onward =>
      clear pools
      xgo_next q heap ⟨pools, bytes'⟩
      xgo_run 590
      have head : Same (h, 24) mid' heap := bytes' _ (by simp)
      refine leads_spentCopy code ready' big (by xgo_midway) now pools far slice
        (coin.same (by region)) ((head.read (by region)).trans data)
        ((head.read (by region)).trans len) ((head.read (by region)).trans cap)
        (same_trans before (bytes' _ (by simp)))
        (fun s one => same_trans (bytes s one) (bytes' s (List.mem_append_left _ one)))
        (fun s one => same_trans (slots s one) ?_) ?_ ?_ ?_ ?_
      · revert s
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> region
      all_goals simp only [↓readPut]
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
