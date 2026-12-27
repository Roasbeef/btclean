import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedMake
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedInputs

/-!
  # The empty array of outpoints in btcd's findInputsToFetch on x86-64

  Checked claims:
  * `leads_needMake`: `findInputsToFetch` allocates an array for the outpoints.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Fresh Given PlaceView same_trans)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt word_pred)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n height cost cost' D : Nat} {p a v b : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new ws : List (Word × Nat)} {depth k cap : Nat} {t : CoinTable}
  {pos : Hash256 → Option Nat} {r : Nat → Word} {m start : Memory} {g : Flags} {fs : Word}

/-- btcd skips the first pointer of an array. The offset is zero for an array with one element. -/
theorem second_offset {w : Word} (low : 2 ≤ w.toNat) (high : w.toNat < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      ((-(w + 18446744073709551615#64)).sshiftRight 63) &&& 8#32) = 8#64 := by
  replace low : 2#64 ≤ w := low
  replace high : w < 9223372036854775808#64 := high
  bv_decide

set_option maxRecDepth 65536 in
/-- The array has room for one outpoint for each transaction. -/
theorem leads_needMake {post : State → Prop} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (places : PlaceLibrary G M) (some_ : 0 < txs.length) (few : txs.length < 2 ^ 24)
    (deep : G.deep + 632 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (mid : Midway G 600 u start r m)
    (state : NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new
      (k + (G.fee + 72 * txs.length)) p bs txs hs₀ hs ms [] n t pos txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m) (fit : txs.length ≤ cap)
    (high : cap < 2 ^ 63) (at3 : r 3 = BitVec.ofNat 64 txs.length)
    (next : ∀ q g heap new d,
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * txs.length)] n t pos txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d txs.length [] heap →
      readLE heap (u 4 + 18446744073709551184#64) 8 = BitVec.ofNat 64 (txs.length - 1) →
      (1 < txs.length → readLE heap (u 4 + 18446744073709551552#64) 8 = a + 8#64) →
      NeedRegs a d txs.length 0 txs.length 0 q →
      Leads G.p G.lib ⟨0x7c0d72#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c0d11#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, -, far, off, coins,
    ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨saved₁, saved₂, list', count', room', map', at_b⟩ := kept
  delta needWrites needHolds at *
  have ready' := ready
  xgo_resume 600
  have own : Within S.I (0xa42e20#64, 48) := gl.outPoint.own
  have size : readLE S.start 0xa42e20#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  have was := pool.join mine
  have able := now.able
  have living := fun mid (stores : Changes (needWrites (u 4)) m mid) => (now.stores stores).live
  have beyond : ∀ (mid heap : Memory) s, Changes (needWrites (u 4)) m mid →
      Fresh G.base mid heap [] s → Away s (needHolds (u 4) v b) := fun mid heap s stores new =>
    (now.stores stores).away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
  have pools := was
  xgo_run
  xgo_keep pools lib.rt.makeSlice S _ _ _ _ 36 0 txs.length 4 with q heap ⟨made, cells, -⟩
  replace cells : Owned (reads G.p) (writes G.p) 4 _ := cells
  xgo_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run 370
  rw [word_pred some_] at *
  have made' := (made.chain (old' := []) (fun _ mem => nomatch mem) (living _ (by region))).last
    (now.held _ (.head _))
  have spot := beyond _ _ _ (by region) made
  have all := pools.cons_stores was able (by region) made
  refine leads_name (fun last => CoinCode G last ∧
    Changes [(u 4 + 18446744073709551008#64, 184), (u 4 + 18446744073709551520#64, 40)] heap last ∧
    NeedKept u v b a height txs.length cap p last ∧
    readLE last (u 4 + 18446744073709551184#64) 8 = BitVec.ofNat 64 (txs.length - 1) ∧
    (1 < txs.length → readLE last (u 4 + 18446744073709551552#64) 8 = a + 8#64) ∧
    readLE last (u 4) 8 = readLE start (u 4) 8 ∧
    readLE last (u 4 + 18446744073709551608#64) 8 = u 5)
    ⟨⟨sigs, scripts, merkle, sizes, code⟩, by region, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?place, ?_,
      ?_⟩ ?onward
  case place =>
    intro one
    simp only [readMemory]
    rw [second_offset (by simp only [BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_ofNat]; omega)]
    exact BitVec.add_comm ..
  case onward =>
    clear sigs scripts merkle sizes code
    intro last ⟨code, stores, kept, most, place, back, saved⟩
    have clear₁ := fun s mem => all.away s mem _ (.head _)
    obtain ⟨now, pools'⟩ := now.unpick all spot
    replace now := now.less (w' := needWrites (u 4)) (l' := needHolds (u 4) v b)
      (n' := new) (d := depth) (k' := k) (by region) (by region)
      (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)
    replace pools' := pools'.less (qs := needHolds (u 4) v b) (by region)
    have same₁ := pools'.same (by region) stores
    obtain ⟨now, pools'⟩ := now.commit pools' (stores.mono (by simp))
    have same := fun s mem => same_trans (bytes s mem) (same₁ s (.tail _ mem))
    refine next _ _ last new (q 0) ⟨code, now, pools'.sub fun s mem => ?_,
      pools'.sub fun s mem => ?_, pools'.sub fun s mem => ?_, fun s mem => ?_, fun s mem => ?_,
      coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem),
      ⟨f, places.same map fun s mem => same s (List.mem_append_right _ mem), at_f⟩,
      fun s mem => (fresh s mem).last (pools'.held s (.tail _ (List.mem_append_left _ mem)))⟩
      (by xgo_midway) kept ⟨cells, (fun i lt => nomatch lt), Nat.zero_le _, by omega,
        made'.last (pools'.held _ (.head _))⟩ most place ⟨?_, ?_, fun one => ?_, ?_, ?_, ?_⟩
    · exact .tail _ (List.mem_append_left _ mem)
    · exact .tail _ (List.mem_append_right _ mem)
    · exact List.mem_singleton.mp mem ▸ .head _
    · exact fun t one => (List.mem_append.mp one).elim
        (fun one => far s mem t (List.mem_append_left _ one))
        fun one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_left _ mem)
    · exact fun t one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_right _ mem)
    all_goals simp only [↓readPut]
    rw [second_offset (by simp only [BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_ofNat]; omega)]
    exact BitVec.add_comm ..
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
