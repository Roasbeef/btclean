import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedInputs

/-!
  # The empty array of outpoints in btcd's findInputsToFetch on RV64

  Checked claims:
  * `leads_needMake`: `findInputsToFetch` allocates an array for the outpoints.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {n height : Nat} {p a v b : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new : List (Word × Nat)} {depth k cap : Nat} {t : CoinTable}
  {g : Hash256 → Option Nat} {r : Nat → Word} {m : Memory}

/-- One less. -/
theorem word_pred {n : Nat} (pos : 0 < n) :
    BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- btcd skips the first pointer of an array. The offset is zero for an array with one element. -/
theorem second_place {w : Word} (low : 2 ≤ w.toNat) (high : w.toNat < 2 ^ 63) :
    BitVec.sshiftRight (0#64 - (w + 18446744073709551615#64)) 63 &&& 8#64 = 8#64 := by
  replace low : 2#64 ≤ w := low
  replace high : w < 9223372036854775808#64 := high
  bv_decide

set_option maxRecDepth 65536 in
/-- The array has room for one outpoint for each transaction. -/
theorem leads_needMake {post : State → Prop} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (places : PlaceLibrary G M) (some_ : 0 < txs.length) (few : txs.length < 2 ^ 24)
    (deep : G.deep + 584 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)])
    (state : NeedState G S V M A (u 2) v b depth new (k + (G.fee + 72 * txs.length)) p bs txs hs₀
      hs ms [] n t g txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m) (fit : txs.length ≤ cap)
    (high : cap < 2 ^ 63)
    (top : r 2 = u 2 + 18446744073709551008#64) (thread : r 27 = G.thread)
    (at11 : r 11 = BitVec.ofNat 64 txs.length)
    (next : ∀ q heap new d,
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * txs.length)] n t g
        txs.length heap →
      NeedKept u v b a height txs.length cap p heap → NeedAt G A d txs.length [] heap →
      readLE heap (u 2 + 18446744073709551192#64) 8 = BitVec.ofNat 64 (txs.length - 1) →
      NeedRegs G (u 2) a d txs.length 0 txs.length 0 q →
      Leads G.p G.lib ⟨0x2f8af6#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f8ab6#64, r, m⟩ post := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, -, far,
    off, coins, ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨back, saved, saved', list', count', room', map', at_b⟩ := kept
  have away' := away
  delta needWrites needHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  have own : Within S.I (0x52c880#64, 48) := gl.outPoint.own
  have size : readLE S.start 0x52c880#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  have was := pool.join mine
  have able := now.able
  have living := now.live
  have beyond : ∀ (heap : Memory) s, Fresh G m heap [] s → Away s (needHolds (u 2) v b) :=
    fun heap s new => now.away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
  have pools := was
  go_run
  go_keep pools lib.rt.makeSlice S _ _ 36 0 txs.length 4 with q heap ⟨made, cells, -⟩
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run 0x12e
  rw [word_pred some_] at *
  let w : List (Word × Nat) := [(u 2 + 18446744073709551008#64, 192)]
  refine leads_name (fun last => CoinCode G.p last ∧ Changes w heap last ∧
    NeedKept u v b a height txs.length cap p last ∧
    readLE last (u 2 + 18446744073709551192#64) 8 = BitVec.ofNat 64 (txs.length - 1))
    ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, by region, ?_, ?_⟩ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  · simp only [readMemory]
  clear jumps reads sigs scripts merkle sizes sanity code
  intro last ⟨code, stores, kept, most⟩
  have spot := beyond _ _ made
  have all := pools.cons_stores was able (by region) made
  have clear₁ := fun s mem => all.away s mem _ (.head _)
  have made' := (made.chain (old' := []) (fun _ mem => nomatch mem) living).last
    (now.held _ (.head _))
  obtain ⟨now, pools'⟩ := now.unpick all spot
  replace now := now.less (w' := needWrites (u 2)) (l' := needHolds (u 2) v b)
    (n' := new) (d := depth) (k' := k) (by region) (by region)
    (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)
  replace pools' := pools'.less (qs := needHolds (u 2) v b) (by region)
  have same₁ := pools'.same (by region) stores
  obtain ⟨now, pools'⟩ := now.commit pools' (stores.mono (by simp [w]))
  have same := fun s mem => same_trans (bytes s mem) (same₁ s (.tail _ mem))
  refine next _ last new (q 10) ⟨code, now, pools'.sub fun s mem => ?_, pools'.sub fun s mem => ?_,
    pools'.sub fun s mem => ?_, fun s mem => ?_, fun s mem => ?_,
    coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem),
    ⟨f, places.same map fun s mem => same s (List.mem_append_right _ mem), at_f⟩,
    fun s mem => (fresh s mem).last (pools'.held s (.tail _ (List.mem_append_left _ mem)))⟩
    kept ⟨cells, (fun i lt => nomatch lt), Nat.zero_le _, by omega,
      made'.last (pools'.held _ (.head _))⟩ most ⟨?_, ?_, ?_, fun one => ?_, ?_, ?_, ?_, ?_⟩
  · exact .tail _ (List.mem_append_left _ mem)
  · exact .tail _ (List.mem_append_right _ mem)
  · exact List.mem_singleton.mp mem ▸ .head _
  · exact fun t one => (List.mem_append.mp one).elim
      (fun one => far s mem t (List.mem_append_left _ one))
      fun one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_left _ mem)
  · exact fun t one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_right _ mem)
  · assumption
  · assumption
  · simp only [↓readPut]
  · simp only [↓readPut]
    rw [second_place (by simp only [BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_ofNat]; omega)]
    exact BitVec.add_comm ..
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]

end BtcLean.Impl.ISA.RV64.Chain
