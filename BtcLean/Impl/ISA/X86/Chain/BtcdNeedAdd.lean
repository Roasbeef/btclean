import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedAdd
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedPlaces

/-!
  # Outputs of the block itself in btcd's findInputsToFetch on x86-64

  Checked claims:
  * `leads_needAdd`: `findInputsToFetch` puts the outputs of a transaction of the block into the
    view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BoxAt CoinMapView Given PlaceView Pointers)
open BtcLean.Impl.ISA.RV64.Chain (Bounded NeedAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n height c cost cost' D : Nat} {p a v b d z : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new ws : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {pos : Hash256 → Option Nat} {r : Nat → Word} {m start : Memory} {tx : Tx}
  {g : Flags} {fs : Word}

/-- What the function keeps for its loops: the transaction and the input at which it looks. The
pointers to the inputs start at `z`. -/
structure NeedLoop (x a z : Word) (len i count j : Nat) (m : Memory) : Prop where
  /-- The number of transactions without the coinbase. -/
  most : readLE m (x + 18446744073709551184#64) 8 = BitVec.ofNat 64 (len - 1)
  /-- The number of the transaction. -/
  index : readLE m (x + 18446744073709551152#64) 8 = BitVec.ofNat 64 i
  /-- The pointers to the transactions without the coinbase. -/
  place : readLE m (x + 18446744073709551552#64) 8 = a + 8#64
  /-- The number of its inputs. -/
  inputs : readLE m (x + 18446744073709551176#64) 8 = BitVec.ofNat 64 count
  /-- The number of the input. -/
  number : readLE m (x + 18446744073709551168#64) 8 = BitVec.ofNat 64 j
  /-- The pointers to the inputs. -/
  cells : readLE m (x + 18446744073709551544#64) 8 = z

/-- What the function keeps of the slice of outpoints during the calls. -/
structure NeedSlice (x d : Word) (room len : Nat) (m : Memory) : Prop where
  /-- The array. -/
  data : readLE m (x + 18446744073709551536#64) 8 = d
  /-- The number of outpoints. -/
  len : readLE m (x + 18446744073709551136#64) 8 = BitVec.ofNat 64 len
  /-- The capacity. -/
  cap : readLE m (x + 18446744073709551144#64) 8 = BitVec.ofNat 64 room

set_option maxRecDepth 65536 in
/-- The function has found the transaction `tx` with the number `c`. -/
theorem leads_needAdd {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places : PlaceLibrary G M)
    (rows : Pointers G.base S (BoxAt G.base S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31) (deep : G.deep + 632 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 16)) (view : Shown (reads G.p) 8 (v, 8))
    (block : Shown (reads G.p) 8 (b, 104))
    (mid : Midway G 600 u start r m)
    (state : NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new (k + e) p bs txs hs₀ hs
      ms [(d, 36 * room)] n t pos txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m)
    (list : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l m)
    (loop : NeedLoop (u 4) a z txs.length i count j m)
    (slice : NeedSlice (u 4) d room l.length m) (one : txs[c]? = some tx) (bound : Bounded tx)
    (cheap : idCost G tx + addCost G V tx.body.outputs.val.length n ≤ e)
    (at2 : r 2 = BitVec.ofNat 64 c)
    (next : ∀ q g heap hs new,
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * room)] (n + tx.body.outputs.val.length)
        (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates) pos txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap →
      NeedLoop (u 4) a z txs.length i count j heap → q 0 = d →
      q 3 = BitVec.ofNat 64 l.length → q 1 = BitVec.ofNat 64 room →
      Leads G.p G.lib ⟨0x7c0da7#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c0e49#64, r, g, m, fs⟩ post := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other, far, off, coins,
    ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨shown, own', box⟩ := rows.at_ lt
  replace shown : Shown (reads G.p) 8 _ := shown
  obtain ⟨saved₁, saved₂, list', count', room', map', at_⟩ := kept
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  obtain ⟨data, len, cap'⟩ := slice
  delta needWrites needHolds at *
  have at_c := at_bs c lt
  have ready' := ready
  xgo_resume 600
  xgo_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run 611
  simp only [index_eight]
  generalize a + BitVec.ofNat 64 (8 * c) = s at *
  xgo_run
  refine leads_callAddAll (i := c) (height := height) lib gl now pool (mine.join other) far
    ⟨sigs, scripts, merkle, sizes, code⟩ coins at_c (List.getElem?_eq_getElem lt) bound.1
    bound.2.2.1 bound.2.2.2 low ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ ?_ ?_ ?_ view
    ?_ ?_ ?onward
  case onward =>
    xgo_next q heap ⟨others, bytes, hs', coins, pool, far, fresh'⟩
    have others' := others
    obtain ⟨mine, other⟩ := others.split
    have same_ : Same (d, 36 * room) m heap := bytes _ (List.mem_append_right _ (.head _))
    xgo_run 423
    refine next _ _ heap hs' new ⟨⟨sigs, scripts, merkle, sizes, code⟩,
      now.cheaper (by omega), pool, mine, other, far, off, coins,
      ⟨f, places.same map fun s mem => bytes s (List.mem_append_left _ mem), at_f⟩,
      fun s mem => (fresh' s mem).trace fresh⟩ (by xgo_midway) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      (list.same same_ (other.held _ (.head _))) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
    all_goals first | simp only [readMemory] | simp only [↓readPut]
  all_goals xgo_side
  exact height_low low

end BtcLean.Impl.ISA.X86.Chain
