import BtcLean.Impl.ISA.X86.Chain.BtcdLoadPut

/-!
  # The copy of an entry of the coin cache on x86-64

  Checked claims:
  * `leads_loadCopy`: `fetchUtxosFromCache` copies an entry of the cache to a new object.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinEntryAt CoinMapView Fresh Given Pool flagByte same_all same_off
  same_trans)
open BtcLean.Impl.ISA.RV64.Chain (height_stored)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word}
  {m start : Memory} {n : Nat} {p d a v z : Word} {hs hs₀ ks new ws : List (Word × Nat)}
  {depth k cost cost' D : Nat} {t : CoinTable} {g : Flags} {fs : Word}

/-- The byte of flags stays when the function copies it. -/
private theorem flag_kept (e : CoinEntry) : BitVec.setWidth 64 (BitVec.setWidth 8
    (BitVec.ofNat 64 (flagByte e) >>> 0)) = BitVec.ofNat 64 (flagByte e) := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

set_option maxRecDepth 65536 in
/-- The function copies the entry at `a`. -/
theorem leads_loadCopy {i len : Nat} {e : CoinEntry} {post : State → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(v, 8)] D cost) (big : 88 ≤ D)
    (mid : Midway G 80 u start r m)
    (state : LoadState G S V ⟨u 4, ws, cost', start⟩ (u 4) v depth new k p hs₀ hs ks n t m)
    (kept : LoadKept u v z d len p m) (entry : CoinEntryAt G.base S m a e) (mem : (a, 40) ∈ ks)
    (deep : G.deep ≤ depth) (cheap : G.fee ≤ k)
    (at2 : r 2 = a) (slot : readLE m (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i)
    (next : ∀ q g heap new y,
      LoadState G S V ⟨u 4, ws, cost', start⟩ (u 4) v depth new (k - G.fee) p hs₀ hs ks n t heap →
      Midway G 80 u start q heap → LoadKept u v z d len p heap → CoinEntryAt G.base S heap y e →
      Pool G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551528#64) (loadHolds (u 4) v)
        [(y, 40)] heap →
      Away (y, 40) (hs ++ ks) → Fresh G.base start heap [] (y, 40) →
      q 1 = BitVec.ofNat 64 i → q 2 = y →
      readLE heap (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i →
      Leads G.p G.lib ⟨0x7c7d9f#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c7d3b#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far, coins,
    fresh, same⟩ := state
  obtain ⟨count, rows, saved, saved', total, map⟩ := kept
  delta loadWrites loadHolds at *
  have size : readLE S.start 0xa667c0#64 8 = 40#64 := gl.entry.read 0 8 40 (by decide)
  have own_ : Within S.I (0xa667c0#64, 48) := gl.entry.own
  have rt := lib.rt
  have barrier := rt.flag
  have ready' := ready
  xgo_resume 80
  xgo_run
  have pools := pool.join other
  have living := (now.stores (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m
    (u 4 + 18446744073709551592#64) a) (u 4 + 18446744073709551528#64) 8158540#64)
    (by region)).live
  have was := pools
  have able := now.able
  xgo_keep pools rt.newObject S _ _ _ _ 40 8 with y heap ⟨made, cells, zeros⟩
  replace pools := pools.cons_stores was able (by region) made
  replace entry := entry.same (bytes _ (List.mem_append_right _ mem))
  have clear := pools.away _ (List.mem_append_right _ mem)
  have cells' : Owned (reads G.p) (writes G.p) 8 _ := entry.cells
  replace cells : Owned (reads G.p) (writes G.p) 8 _ := cells
  have all := bytes
  clear bytes
  xgo_run
  xgo_meet_keep pools 0x7c7d7c [1 ↦ a, 6 ↦ readLE heap (a + 8#64) 8, 0 ↦ y 0] with q' last
  replace all := same_all all bytes
  have before := entry
  replace entry := entry.same (bytes _ (List.mem_append_right _ mem))
  have old : readLE last (a + 8#64) 8 = readLE heap (a + 8#64) 8 :=
    (bytes _ (List.mem_append_right _ mem)).read (by region)
  clear bytes
  xgo_run 255
  obtain ⟨-, -, -, -, -, -, height, low, flags⟩ := entry
  obtain ⟨some, -, amount, script, len_, ⟨cap, space, roomy, big'⟩, -, -, -⟩ := before
  refine leads_name (fun final => (CoinCode G final ∧ Changes [(y 0, 40)] last final) ∧
    CoinEntryAt G.base S final (y 0) e) ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩,
      by region⟩, made.ne_zero (by decide), cells, ?_, ?_, ?_, ⟨cap, ?_, roomy, big'⟩, ?_, low,
        ?_⟩ ?onward
  case onward =>
    clear sigs scripts merkle sizes code
    intro final ⟨⟨code, stores⟩, copy⟩
    have kept : LoadKept u v z d len p final := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have slot' : readLE final (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i := by
      simp only [readMemory]
    have near (s : Word × Nat) (one : s ∈ hs ++ ks) : Apart (y 0, 40) s :=
      (pools.away s one _ (.head _)).symm
    replace all := same_all all fun s one => same_off stores
      (away_cons (near s one).symm away_nil)
    have own : Away (y 0, 40) [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 40), (u 4, 8),
      (v, 8)] := by region
    have back' : readLE final (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
    have saved' : readLE final (u 4 + 18446744073709551608#64) 8 = u 5 := by
      simp only [readMemory]
    obtain ⟨now, pools⟩ := now.commit pools (stores.mono (by simp))
    have fresh' : Fresh G.base start final [] (y 0, 40) :=
      (made.chain (old' := []) (fun _ mem => (nomatch mem)) living).last (now.held _ (.head _))
    obtain ⟨now, pools⟩ := now.unpick pools own
    have ⟨one, two⟩ := (pools.sub (ks := hs ++ ks) fun s one => .tail _ one).split
    refine next _ _ final new (y 0) ⟨code, now, one, two, far, ?_, ?_, ?_⟩ ?mid kept
      copy (pools.sub fun s one => ?_) near fresh' ?_ ?_ slot'
    case mid => xgo_midway
    · exact coins.same lib.maps fun s one => all s (List.mem_append_left _ one)
    · exact fun s one' => (fresh s one').last (one.held s one')
    · exact fun s one => same_trans (same s one) (all s (List.mem_append_right _ one))
    · exact List.mem_singleton.mp one ▸ .head _
    all_goals simp only [↓readPut]
  all_goals simp only [readMemory]
  · exact script
  · exact height_stored low
  · exact flag_kept e

end BtcLean.Impl.ISA.X86.Chain
