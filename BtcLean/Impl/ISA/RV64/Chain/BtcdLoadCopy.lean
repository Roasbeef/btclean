import BtcLean.Impl.ISA.RV64.Chain.BtcdLoadPut

/-!
  # The copy of an entry of the coin cache on RV64

  Checked claims:
  * `leads_loadCopy`: `fetchUtxosFromCache` copies an entry of the cache to a new object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r u : Nat → Word}
  {m heap : Memory} {n : Nat} {p d a v z : Word} {hs hs₀ ks new : List (Word × Nat)}
  {depth k : Nat} {t : CoinTable}

set_option maxRecDepth 65536 in
/-- The function copies the entry at `a`. -/
theorem leads_loadCopy {i len : Nat} {e : CoinEntry} {post : State → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (state : LoadState G S V A (u 2) v depth new k p hs₀ hs ks n t m)
    (kept : LoadKept u v z len p m) (entry : CoinEntryAt G S m a e) (mem : (a, 40) ∈ ks)
    (deep : G.deep ≤ depth) (cheap : G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551536#64, 80))
    (away : Away (u 2 + 18446744073709551536#64, 80) [(u 2 + 8#64, 40), (v, 8)])
    (top : r 2 = u 2 + 18446744073709551536#64) (thread : r 27 = G.thread)
    (at6 : r 6 = a)
    (slot : readLE m (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 i)
    (place : readLE m (u 2 + 18446744073709551608#64) 8 = d)
    (next : ∀ q heap new y,
      LoadState G S V A (u 2) v depth new (k - G.fee) p hs₀ hs ks n t heap →
      LoadKept u v z len p heap → CoinEntryAt G S heap y e →
      Pool G S A (u 2 + 18446744073709551536#64) (loadHolds (u 2) v) [(y, 40)] heap →
      Away (y, 40) (hs ++ ks) → Fresh G A.mem heap [] (y, 40) →
      q 2 = u 2 + 18446744073709551536#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 i → q 6 = y →
      readLE heap (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 i →
      readLE heap (u 2 + 18446744073709551608#64) 8 = d →
      Leads G.p G.lib ⟨0x2f2f6a#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f2f10#64, r, m⟩ post := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, other, far, coins,
    fresh, same⟩ := state
  obtain ⟨back, count, saved, saved', total, map⟩ := kept
  delta loadWrites loadHolds at *
  have still := now.world.still
  have skirts := now.skirts
  have size : readLE S.start 0x531ec0#64 8 = 40#64 := gl.entry.read 0 8 40 (by decide)
  have own_ : Within S.I (0x531ec0#64, 48) := gl.entry.own
  have rt := lib.rt
  have barrier := rt.flag
  go_run
  have pools := pool.join other
  have living := (now.stores (m' := Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551600#64) a)
    (by region)).live
  have was := pools
  have able := now.able
  go_keep pools rt.newObject S _ _ 40 8 with y heap ⟨made, cells, zeros⟩
  replace pools := pools.cons_stores was able (by region) made
  replace entry := entry.same (bytes _ (List.mem_append_right _ mem))
  have clear := pools.away _ (List.mem_append_right _ mem)
  have cells' := entry.cells
  have all := bytes
  clear bytes
  go_run
  go_meet_keep pools 0x2f2f50 [5 ↦ a, 8, 10 ↦ y 10] with q' last
  replace all := same_all all bytes
  have before := entry
  replace entry := entry.same (bytes _ (List.mem_append_right _ mem))
  clear bytes
  go_run 0xea
  obtain ⟨-, -, -, -, -, -, height, low, flags⟩ := entry
  obtain ⟨some, -, amount, script, len_, ⟨cap, space, roomy, big⟩, -, -, -⟩ := before
  refine leads_name (fun final => (CoinCode G.p final ∧ Changes [(y 10, 40)] last final) ∧
    CoinEntryAt G S final (y 10) e) ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
      by region⟩, made.ne_zero (by decide), cells, ?_, ?_, ?_, ⟨cap, ?_, roomy, big⟩, ?_, low,
        ?_⟩ ?_
  case refine_7 =>
    clear jumps reads sigs scripts merkle sizes sanity code
    intro final ⟨⟨code, stores⟩, copy⟩
    have kept : LoadKept u v z len p final := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have slot' : readLE final (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 i := by
      simp only [readMemory]
    have place' : readLE final (u 2 + 18446744073709551608#64) 8 = d := by
      simp only [readMemory]
    have near (s : Word × Nat) (one : s ∈ hs ++ ks) : Apart (y 10, 40) s :=
      (pools.away s one _ (.head _)).symm
    replace all := same_all all fun s one => same_off stores
      (away_cons (near s one).symm away_nil)
    have own : Away (y 10, 40) [(u 2 + 18446744073709551536#64, 80), (u 2 + 8#64, 40), (v, 8)] := by
      region
    obtain ⟨now, pools⟩ := now.commit pools (stores.mono (by simp))
    have fresh' : Fresh G A.mem final [] (y 10, 40) :=
      (made.chain (old' := []) (fun _ mem => (nomatch mem)) living).last (now.held _ (.head _))
    obtain ⟨now, pools⟩ := now.unpick pools own
    have ⟨one, two⟩ := (pools.sub (ks := hs ++ ks) fun s one => .tail _ one).split
    refine next _ final new (y 10) ⟨code, now, one, two, far, ?_, ?_, ?_⟩ kept copy
      (pools.sub fun s one => ?_) near fresh' ?_ ?_ ?_ ?_ slot' place'
    · exact coins.same lib.maps fun s one => all s (List.mem_append_left _ one)
    · exact fun s one' => (fresh s one').last (one.held s one')
    · exact fun s one => same_trans (same s one) (all s (List.mem_append_right _ one))
    · exact List.mem_singleton.mp one ▸ .head _
    all_goals simp only [↓readPut]
  all_goals simp only [readMemory]
  · exact script
  · rw [signed_height low]
    exact height_stored low
  · have small : flagByte e < 16 := by
      unfold flagByte
      split <;> split <;> split <;> split <;> decide
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_zero]
    omega

end BtcLean.Impl.ISA.RV64.Chain
