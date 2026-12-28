import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedPlaces
import BtcLean.Impl.ISA.RV64.Chain.NeedAt
import BtcLean.Impl.ISA.RV64.Chain.NeedLoop

/-!
  # Outputs of the block itself in btcd's findInputsToFetch on RV64

  Checked claims:
  * `leads_needAdd`: `findInputsToFetch` puts the outputs of a transaction of the block into the
    view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {n height c : Nat} {p a x v b d y : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms ks new : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {g : Hash256 → Option Nat} {q r : Nat → Word} {m : Memory} {tx : Tx}

/-- What the function keeps of the slice of outpoints during the calls. -/
structure NeedSlice (x d : Word) (room len : Nat) (m : Memory) : Prop where
  /-- The array. -/
  data : readLE m (x + 18446744073709551544#64) 8 = d
  /-- The number of outpoints. -/
  len : readLE m (x + 18446744073709551144#64) 8 = BitVec.ofNat 64 len
  /-- The capacity. -/
  cap : readLE m (x + 18446744073709551152#64) 8 = BitVec.ofNat 64 room

/-- The place of the pointer with the number `c`. -/
theorem pointer_place (a : Word) (c : Nat) :
    BitVec.ofNat 64 c <<< 3 + a = a + BitVec.ofNat 64 (8 * c) := by
  rw [BitVec.add_comm, Nat.mul_comm, BitVec.ofNat_mul]
  congr 1
  generalize BitVec.ofNat 64 c = z
  bv_decide

set_option maxRecDepth 65536 in
/-- The function has found the transaction `tx` with the number `c`. -/
theorem leads_needAdd {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places : PlaceLibrary G M)
    (rows : Pointers G S (BoxAt G S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31) (deep : G.deep + 584 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 16))
    (view : Shown G.p.readable 8 (v, 8)) (block : Shown G.p.readable 8 (b, 104))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)])
    (state : NeedState G S V M A (u 2) v b depth new (k + e) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t g txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m) (list : NeedAt G A d room l m)
    (loop : NeedLoop (u 2) a txs.length i count j y m)
    (slice : NeedSlice (u 2) d room l.length m) (one : txs[c]? = some tx) (bound : Bounded tx)
    (cheap : idCost G tx + addCost G V tx.body.outputs.val.length n ≤ e)
    (top : r 2 = u 2 + 18446744073709551008#64) (thread : r 27 = G.thread)
    (at5 : r 5 = BitVec.ofNat 64 c)
    (next : ∀ q heap hs new,
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * room)]
        (n + tx.body.outputs.val.length)
        (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates) g txs.length heap →
      NeedKept u v b a height txs.length cap p heap → NeedAt G A d room l heap →
      NeedLoop (u 2) a txs.length i count j y heap →
      q 2 = u 2 + 18446744073709551008#64 → q 27 = G.thread → q 10 = d →
      q 11 = BitVec.ofNat 64 l.length → q 12 = BitVec.ofNat 64 room →
      Leads G.p G.lib ⟨0x2f8b14#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f8b72#64, r, m⟩ post := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, other, far,
    off, coins, ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨shown, own', box⟩ := rows.at_ lt
  obtain ⟨back, saved, saved', list', count', room', map', at_⟩ := kept
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  obtain ⟨data, len, cap'⟩ := slice
  delta needWrites needHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have here := at_bs c lt
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run 0x1b8
  rw [pointer_place]
  generalize a + BitVec.ofNat 64 (8 * c) = s at *
  go_run
  refine leads_callAddAll (i := c) (height := height) lib gl now pool (mine.join other) far
    ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ coins here
    (List.getElem?_eq_getElem lt) bound.1 bound.2.2.1 bound.2.2.2 low ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep
    ?_ ?_ ?_ ?_ ?_ ?_ view ?_ ?_ ?next
  case next =>
    go_next q heap ⟨others, bytes, hs', coins, pool, far, fresh'⟩
    have others' := others
    obtain ⟨mine, other⟩ := others.split
    have same_ : Same (d, 36 * room) m heap := bytes _ (List.mem_append_right _ (.head _))
    go_run 0x14c
    refine next _ heap hs' new ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
      now.cheaper (by omega), pool, mine, other, far, off, coins,
      ⟨f, places.same map fun s mem => bytes s (List.mem_append_left _ mem), at_f⟩,
      fun s mem => (fresh' s mem).trace fresh⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      (list.same same_ (other.held _ (.head _))) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
    all_goals first | simp only [readMemory] | simp only [↓readPut]
  all_goals go_side
  exact signed_height low

end BtcLean.Impl.ISA.RV64.Chain
