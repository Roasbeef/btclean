import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite

/-!
  # The slice of outpoints in btcd's findInputsToFetch on RV64

  Checked claims:
  * `NeedAt.moved`: the outpoints are the same in a new array.
  * `leads_needAppend`: `findInputsToFetch` appends the outpoint in its frame to the slice. The
    slice moves to a new array if there is no room.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {n height : Nat} {p a v b d y : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {g : Hash256 → Option Nat} {r : Nat → Word} {m : Memory} {o : OutPoint}

/-- The outpoints are the same in a new array. -/
theorem NeedAt.moved {heap : Memory} {d' : Word} {room' : Nat} (h : NeedAt G A d room l m)
    (copy : Copy m heap d' d (36 * l.length)) (fits : l.length ≤ room') (small : room' < 2 ^ 32)
    (cells : Owned G.p.readable G.p.writable 4 (d', 36 * room'))
    (made : Fresh G A.mem heap [] (d', 36 * room')) : NeedAt G A d' room' l heap where
  cells := cells
  keys i lt := by
    refine .trans (List.map_congr_left fun j mem => ?_) (h.keys i lt)
    have := List.mem_range.mp mem
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copy _ (by omega)
  fits := fits
  small := small
  made := made

set_option maxRecDepth 65536 in
/-- The outpoint is in the frame. -/
theorem leads_needAppend {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places : PlaceLibrary G M) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)])
    (state : NeedState G S V M A (u 2) v b depth new (k + e) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t g txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m) (list : NeedAt G A d room l m)
    (loop : NeedLoop (u 2) a txs.length i count j y m)
    (slice : NeedSlice (u 2) d room l.length m) (few : l.length + 1 < 2 ^ 24)
    (tmp : keyAt m (u 2 + 18446744073709551092#64) 36 = spendKey o)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (top : r 2 = u 2 + 18446744073709551008#64) (thread : r 27 = G.thread)
    (next : ∀ q heap d room new,
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * room)] n t g
        txs.length heap →
      NeedKept u v b a height txs.length cap p heap → NeedAt G A d room (l ++ [o]) heap →
      NeedLoop (u 2) a txs.length i count j y heap →
      q 2 = u 2 + 18446744073709551008#64 → q 27 = G.thread → q 10 = d →
      q 11 = BitVec.ofNat 64 (l ++ [o]).length → q 12 = BitVec.ofNat 64 room →
      Leads G.p G.lib ⟨0x2f8b14#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f8c1c#64, r, m⟩ post := by
  have whole := state
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, other, far,
    off, coins, ⟨f, map, at_f⟩, fresh⟩ := state
  have kept' := kept
  obtain ⟨back, saved, saved', list', count', room', map', at_b⟩ := kept
  have loop' := loop
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  obtain ⟨data, len, cap'⟩ := slice
  have away' := away
  delta needWrites needHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  have fits := list.fits
  have small := list.small
  go_run
  have full : (BitVec.ofNat 64 room).toNat < (BitVec.ofNat 64 l.length + 1#64).toNat ↔
      room < l.length + 1 := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  by_cases more : l.length < room
  · rw [ite_eq_right (full.not.mpr (by omega))]
    go_run 0x27e
    refine leads_needWrite lib places frame away' { whole with
      now := whole.now.cheaper (Nat.le_add_right _ _) } kept' list loop' more tmp ?_ ?_ ?_ ?_ ?_
      fun q heap new => next q heap d room new
    all_goals simp only [↓readPut]
  · rw [ite_eq_left (full.mpr (by omega))]
    obtain rfl : room = l.length := by omega
    have own : Within S.I (0x52c880#64, 48) := gl.outPoint.own
    have size : readLE S.start 0x52c880#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
    have shown : Shown G.p.readable 4 (d, 36 * l.length) := list.cells.toShown
    have fresh₂ := list.made
    obtain ⟨now, pools, spot⟩ := now.pick (s := (d, 36 * l.length)) (ks := hs ++ ms)
      (pool.join (mine.join other)) (by simp) (fun s mem => by
        simp only [List.mem_append] at mem ⊢; tauto) fun s mem =>
          (List.mem_append.mp mem).elim
            (fun mem => (far s mem _ (List.mem_append_right _ (.head _))).symm)
            fun mem => (off s mem _ (.head _)).symm
    have was := pools
    have able := now.able
    have living := now.live
    have beyond : ∀ (heap : Memory) s, Fresh G m heap [] s → Away s ((d, 36 * l.length) ::
        needHolds (u 2) v b) := fun heap s new =>
      now.away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
    go_run
    go_keep pools lib.msg.growSlice S _ _ 36 l.length 1 l.length 4 with q heap
      ⟨room', enough, bound, len', cap', made, cells, copy⟩
    · exact (BitVec.ofNat_add _ 1).symm
    have spot' := beyond _ _ made
    replace pools := pools.cons_stores was able (by region) made
    have same := bytes
    have kept : NeedKept u v b a height txs.length cap p heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have loop : NeedLoop (u 2) a txs.length i count j y heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have tmp' : keyAt heap (u 2 + 18446744073709551092#64) 36 = spendKey o := by
      refine (key_same (?_ : Same (u 2 + 18446744073709551092#64, 36) m heap)).trans tmp
      region
    have made' := (made.chain (old' := []) (fun _ mem => nomatch mem) living).last
      (now.held _ (.head _))
    have clear₁ := fun s mem => pools.away s mem _ (.head _)
    obtain ⟨now, pools⟩ := now.unpick pools spot'
    replace pools := pools.less (qs := needHolds (u 2) v b) fun s mem => ⟨s, .tail _ mem, .refl⟩
    have now : Now G S A (u 2 + 18446744073709551008#64) depth (needWrites (u 2))
      (needHolds (u 2) v b) _ k heap := now.less (fun s mem => ⟨s, .tail _ mem, .refl⟩)
        (fun s mem => ⟨s, .tail _ mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)
    refine leads_needWrite (d := q 10) (room := room') (l := l) (o := o) lib places frame away'
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pools.sub fun s mem => ?_,
        pools.sub fun s mem => ?_, pools.sub fun s mem => ?_, fun s mem => ?_, fun s mem => ?_,
        coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem),
        ⟨f, places.same map fun s mem => same s (List.mem_append_right _ mem), at_f⟩,
        fun s mem => (fresh s mem).last (pools.held s (.tail _ (List.mem_append_left _ mem)))⟩
      kept (list.moved copy (by omega) (by omega) cells made') loop (by omega) tmp' ?_ ?_ rfl ?_ ?_
      fun q heap new => next q heap _ room' new
    · exact .tail _ (List.mem_append_left _ mem)
    · exact .tail _ (List.mem_append_right _ mem)
    · exact List.mem_singleton.mp mem ▸ .head _
    · exact fun t one => (List.mem_append.mp one).elim
        (fun one => far s mem t (List.mem_append_left _ one))
        fun one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_left _ mem)
    · exact fun t one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_right _ mem)
    · assumption
    · assumption
    · exact len'.trans (BitVec.ofNat_add _ 1)
    · assumption

end BtcLean.Impl.ISA.RV64.Chain
