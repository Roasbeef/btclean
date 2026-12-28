import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedGrow
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedWrite

/-!
  # The slice of outpoints in btcd's findInputsToFetch on x86-64

  Checked claims:
  * `NeedAt.moved`: the outpoints are the same in a new array.
  * `leads_needAppend`: `findInputsToFetch` appends the outpoint in its frame to the slice. The
    slice moves to a new array if there is no room.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Fresh Given Now PlaceView keyAt key_same spendKey)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n height cost cost' D : Nat} {p a v b d z : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new ws : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {pos : Hash256 → Option Nat} {r : Nat → Word} {m start : Memory}
  {o : OutPoint} {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The outpoint is in the frame. -/
theorem leads_needAppend {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places : PlaceLibrary G M) (deep : G.deep ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (mid : Midway G 600 u start r m)
    (state : NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new (k + e) p bs txs hs₀ hs
      ms [(d, 36 * room)] n t pos txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m)
    (list : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l m)
    (loop : NeedLoop (u 4) a z txs.length i count j m)
    (slice : NeedSlice (u 4) d room l.length m) (few : l.length + 1 < 2 ^ 24)
    (tmp : keyAt m (u 4 + 18446744073709551084#64) 36 = spendKey o)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (next : ∀ q g heap d room new,
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * room)] n t pos txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room (l ++ [o]) heap →
      NeedLoop (u 4) a z txs.length i count j heap → q 0 = d →
      q 3 = BitVec.ofNat 64 (l ++ [o]).length → q 1 = BitVec.ofNat 64 room →
      Leads G.p G.lib ⟨0x7c8207#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c835b#64, r, g, m, fs⟩ post := by
  have whole := state
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other, far, off, coins,
    ⟨f, map, at_f⟩, fresh⟩ := state
  have kept' := kept
  obtain ⟨saved₁, saved₂, list', count', room', map', at_b⟩ := kept
  have loop' := loop
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  obtain ⟨data, len, cap'⟩ := slice
  delta needWrites needHolds at *
  have ready' := ready
  xgo_resume 600
  have fits := list.fits
  have small := list.small
  xgo_run
  rw [← BitVec.ofNat_add]
  have full : (BitVec.ofNat 64 room).toNat < (BitVec.ofNat 64 (l.length + 1)).toNat ↔
      room < l.length + 1 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  by_cases more : l.length < room
  · rw [ite_eq_right (full.not.mpr (by omega))]
    xgo_run 819
    refine leads_needWrite lib places ready' big (by xgo_midway) { whole with
      now := whole.now.cheaper (Nat.le_add_right _ _) } kept' list loop' more tmp ?_ ?_ ?_
      fun q g heap new => next q g heap d room new
    all_goals simp only [↓readPut]
  · rw [ite_eq_left (full.mpr (by omega))]
    obtain rfl : room = l.length := by omega
    have own : Within S.I (0xa4fee0#64, 48) := gl.outPoint.own
    have size : readLE S.start 0xa4fee0#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
    have shown : Shown (reads G.p) 4 (d, 36 * l.length) := list.cells.toShown
    have there : ∀ mid, Changes (needWrites (u 4)) m mid →
        NeedAt G.base ⟨u 4, ws, cost', start⟩ d l.length l mid := fun mid stores =>
      list.same (other.same (by region) stores _ (.head _))
        ((other.stores now.able stores).held _ (.head _))
    obtain ⟨now, pools, spot⟩ := now.pick (s := (d, 36 * l.length)) (ks := hs ++ ms)
      (pool.join (mine.join other)) (by simp) (fun s mem => by
        simp only [List.mem_append] at mem ⊢; tauto) fun s mem =>
          (List.mem_append.mp mem).elim
            (fun mem => (far s mem _ (List.mem_append_right _ (.head _))).symm)
            fun mem => (off s mem _ (.head _)).symm
    have was := pools
    have able := now.able
    have living := fun mid (stores : Changes ((d, 36 * l.length) :: needWrites (u 4)) m mid) =>
      (now.stores stores).live
    have beyond : ∀ (mid heap : Memory) s, Changes ((d, 36 * l.length) :: needWrites (u 4)) m mid →
        Fresh G.base mid heap [] s → Away s ((d, 36 * l.length) :: needHolds (u 4) v b) :=
      fun mid heap s stores new => (now.stores stores).away new (fun s mem => ⟨s, mem, .refl⟩)
        fun _ mem => nomatch mem
    xgo_run
    xgo_keep pools lib.msg.growSlice S _ _ _ _ 36 l.length 1 l.length 4 with q heap
      ⟨room', enough, bound, len', cap', made, cells, copy⟩
    have made' := (made.chain (old' := []) (fun _ mem => nomatch mem) (living _ (by region))).last
      (now.held _ (.head _))
    replace pools := pools.cons_stores was able (by region) made
    replace cells : Owned (reads G.p) (writes G.p) 4 _ := cells
    have same := bytes
    have kept : NeedKept u v b a height txs.length cap p heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have loop : NeedLoop (u 4) a z txs.length i count j heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have tmp' : keyAt heap (u 4 + 18446744073709551084#64) 36 = spendKey o := by
      refine (key_same (?_ : Same (u 4 + 18446744073709551084#64, 36) m heap)).trans tmp
      region
    have mid : Midway G 600 u start q heap := by xgo_midway
    have spot' := beyond _ _ _ (by region) made
    have clear₁ := fun s mem => pools.away s mem _ (.head _)
    obtain ⟨now, pools⟩ := now.unpick pools spot'
    replace pools := pools.less (qs := needHolds (u 4) v b) fun s mem => ⟨s, .tail _ mem, .refl⟩
    have now : Now G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551008#64) depth
      (needWrites (u 4)) (needHolds (u 4) v b) _ k heap := now.less
        (fun s mem => ⟨s, .tail _ mem, .refl⟩) (fun s mem => ⟨s, .tail _ mem, .refl⟩)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)
    refine leads_needWrite (d := q 0) (room := room') (l := l) (o := o) lib places ready' big mid
      ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pools.sub fun s mem => ?_,
        pools.sub fun s mem => ?_, pools.sub fun s mem => ?_, fun s mem => ?_, fun s mem => ?_,
        coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem),
        ⟨f, places.same map fun s mem => same s (List.mem_append_right _ mem), at_f⟩,
        fun s mem => (fresh s mem).last (pools.held s (.tail _ (List.mem_append_left _ mem)))⟩
      kept ((there _ (by region)).moved copy (by omega) (by omega) cells made') loop
      (by omega) tmp' rfl len' cap' fun q g heap new => next q g heap _ room' new
    · exact .tail _ (List.mem_append_left _ mem)
    · exact .tail _ (List.mem_append_right _ mem)
    · exact List.mem_singleton.mp mem ▸ .head _
    · exact fun t one => (List.mem_append.mp one).elim
        (fun one => far s mem t (List.mem_append_left _ one))
        fun one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_left _ mem)
    · exact fun t one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_right _ mem)

end BtcLean.Impl.ISA.X86.Chain
