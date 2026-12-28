import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedInput
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedPush

/-!
  # One input in btcd's findInputsToFetch on x86-64

  Checked claims:
  * `leads_needInput`: `findInputsToFetch` looks at one input of a transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BoxAt CoinMapView Given InputAt Now PlaceView Pointers hashKey
  hashKey_at key_same)
open BtcLean.Impl.ISA.RV64.Chain (Bounded NeedAt le_outCount outCount)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n height cost cost' D : Nat} {p a v b d z : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new ws : List (Word × Nat)} {depth k cap room i j j' count : Nat} {t : CoinTable}
  {l : List OutPoint} {r : Nat → Word} {m start : Memory} {s : SegwitInput} {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The pointers to the inputs start at `z`. The function looks at the input with the number `j` of
the transaction with the number `i + 1`. -/
theorem leads_needInput {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M)
    (rows : Pointers G.base S (BoxAt G.base S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (lt : i < 2 ^ 31) (deep : G.deep + 632 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 16)) (view : Shown (reads G.p) 8 (v, 8))
    (block : Shown (reads G.p) 8 (b, 104)) (mid : Midway G 600 u start r m)
    (state : NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new (k + e) p bs txs hs₀ hs
      ms [(d, 36 * room)] n t (places txs) txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m)
    (list : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l m)
    (loop : NeedLoop (u 4) a z txs.length i count j' m)
    (shown : Shown (reads G.p) 8 (z + BitVec.ofNat 64 (8 * j), 8))
    (own : Within S.I (z + BitVec.ofNat 64 (8 * j), 8))
    (input : InputAt G.base S (S.data (z + BitVec.ofNat 64 (8 * j))) s)
    (few' : l.length + 1 < 2 ^ 24)
    (cheap : ∀ tx ∈ txs, idCost G tx + addCost G V tx.body.outputs.val.length n ≤ e)
    (cheap' : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (at2 : r 2 = BitVec.ofNat 64 room) (at0 : r 0 = d) (at9 : r 9 = BitVec.ofNat 64 l.length)
    (at11 : r 11 = z) (at12 : r 12 = BitVec.ofNat 64 j)
    (next : ∀ q g heap hs d room new,
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * room)] (n + outCount txs)
        (CoinTable.need txs height i (t, l) s.input.prevout).1 (places txs) txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room
        (CoinTable.need txs height i (t, l) s.input.prevout).2 heap →
      NeedLoop (u 4) a z txs.length i count j heap → q 0 = d →
      q 3 = BitVec.ofNat 64 (CoinTable.need txs height i (t, l) s.input.prevout).2.length →
      q 1 = BitVec.ofNat 64 room → Leads G.p G.lib ⟨0x7c8207#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c8256#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other, far, off, coins,
    ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨saved₁, saved₂, list', count', room', map', at_b⟩ := kept
  obtain ⟨most, index, place, inputs, -, cells⟩ := loop
  delta needWrites needHolds at *
  have ready' := ready
  xgo_resume 600
  xgo_run 535
  simp only [index_eight]
  generalize z + BitVec.ofNat 64 (8 * j) = y at *
  have own' : Within S.I (S.data y, 32) := input.own.part (by region)
  have shown' : Shown (reads G.p) 8 _ := input.shown
  xgo_run
  refine leads_placeHas (f := f) (n := txs.length) (b := hashKey s.input.prevout.txid) places_
    (now.input own') ((mine.join (other.join pool)).input own') map ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?key ?_ ?onward
  case onward =>
    xgo_next q heap ⟨pools, bytes, slot, value, answer⟩
    obtain ⟨mine, rest⟩ := pools.split
    have now : Now G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551008#64) depth
      (needWrites (u 4)) (needHolds (u 4) v b) new (k + e) heap := now.less (by region)
        (by region) (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
    replace mine := mine.less (qs := needHolds (u 4) v b) (by region)
    replace rest := rest.less (qs := needHolds (u 4) v b) (by region)
    obtain ⟨other, pool⟩ := rest.split
    delta needWrites needHolds at *
    have kept : NeedKept u v b a height txs.length cap p heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have loop : NeedLoop (u 4) a z txs.length i count j heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have slice : NeedSlice (u 4) d room l.length heap := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory]
    have at_y : readLE heap (u 4 + 18446744073709551520#64) 8 = S.data y := by
      simp only [readMemory]
    have state : NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new (k + e) p bs txs hs₀
      hs ms [(d, 36 * room)] n t (places txs) txs.length heap := by
      refine ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other,
        far, off, coins.same lib.maps fun s mem => bytes s (List.mem_append_right _
          (List.mem_append_right _ mem)), ⟨f, places_.same map fun s mem => bytes s
            (List.mem_append_left _ mem), at_f⟩, fun s mem => (fresh s mem).last (pool.held s mem)⟩
    replace list := list.same (bytes _ (List.mem_append_right _ (.head _)))
      (other.held _ (.head _))
    have look := at_f s.input.prevout.txid
    rw [look] at value answer
    have here : Midway G 600 u start q heap := by xgo_midway
    have load (none : origin txs i s.input.prevout = none) (q : Nat → Word) (g : Flags)
        (mid : Midway G 600 u start q heap) :
        Leads G.p G.lib ⟨0x7c82f5#64, q, g, heap, fs⟩ post := by
      have result : CoinTable.need txs height i (t, l) s.input.prevout =
          (t, if (t s.input.prevout).isSome then l else l ++ [s.input.prevout]) := by
        unfold CoinTable.need
        rw [none]
        dsimp only
        split <;> rfl
      rw [result] at next
      exact leads_needPush lib gl places_ (by omega) ready' big args view mid state kept list loop
        slice few' input at_y cheap' fun q g heap d room new state => next q g heap hs d room
          new { state with coins := state.coins.grow lib.maps (Nat.le_add_right _ _) }
    xgo_run
    cases place_ : places txs s.input.prevout.txid with
    | none =>
      rw [place_] at look answer
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false] at answer
      rw [answer, ite_eq_left rfl]
      exact load (by rw [origin, place_]; rfl) _ _ here
    | some c =>
      rw [place_] at look answer
      simp only [Option.map_some, Option.isSome_some, ite_true] at answer
      obtain ⟨tx, one, -⟩ := places_find place_
      obtain ⟨lt', -⟩ := List.getElem?_eq_some_iff.mp one
      rw [place_] at value
      change readLE heap (q 0) 8 = BitVec.ofNat 64 c at value
      rw [answer, ite_eq_right (by decide)]
      xgo_run
      have order : (BitVec.ofNat 64 i).toInt < (BitVec.ofNat 64 c).toInt ↔ i < c := by
        rw [toInt_small (by omega), toInt_small (by omega)]
        omega
      by_cases early : c ≤ i
      · rw [ite_eq_right (order.not.mpr (by omega))]
        have result : CoinTable.need txs height i (t, l) s.input.prevout =
            (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates, l) := by
          unfold CoinTable.need
          rw [origin, place_, Option.bind_some, ite_eq_left early, one]
        rw [result] at next
        have mem := List.mem_of_getElem? one
        refine leads_needAdd lib gl places_ rows at_bs few low deep ready' big args view block
          (by xgo_midway) state kept list loop slice one (small tx mem) (cheap tx mem) ?_
          fun q g heap hs new state => next q g heap hs d room new { state with
            coins := state.coins.grow lib.maps (Nat.add_le_add_left (le_outCount mem) _) }
        simp only [↓readPut]
      · rw [ite_eq_left (order.mpr (by omega))]
        exact load (by rw [origin, place_, Option.bind_some, ite_eq_right early]) _ _
          (by xgo_midway)
  case key =>
    simp only [↓readPut]
    refine .trans (key_same (?_ : Same (S.data y, 32) S.start _)) (hashKey_at input.hash.value)
    exact fun x hit => (now.stores (by region)).world.still x (own' x hit)
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
