import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedPush

/-!
  # One input in btcd's findInputsToFetch on RV64

  Checked claims:
  * `leads_needInput`: `findInputsToFetch` looks at one input of a transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {n height : Nat} {p a v b d y y' : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new : List (Word × Nat)} {depth k cap room i j j' count : Nat} {t : CoinTable}
  {l : List OutPoint} {r : Nat → Word} {m : Memory} {s : SegwitInput}

/-- One of the transactions does not have more outputs than all of them. -/
theorem le_outCount {tx : Tx} (mem : tx ∈ txs) : tx.body.outputs.val.length ≤ outCount txs :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨tx, mem, rfl⟩)

set_option maxRecDepth 65536 in
/-- The pointer to the input is at `y`. It is the input with the number `j` of the transaction with
the number `i + 1`. -/
theorem leads_needInput {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M)
    (rows : Pointers G S (BoxAt G S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (lt : i < 2 ^ 31) (deep : G.deep + 584 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 16))
    (view : Shown G.p.readable 8 (v, 8)) (block : Shown G.p.readable 8 (b, 104))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)])
    (state : NeedState G S V M A (u 2) v b depth new (k + e) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t (places txs) txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m) (list : NeedAt G A d room l m)
    (loop : NeedLoop (u 2) a txs.length i count j' y' m)
    (shown : Shown G.p.readable 8 (y, 8)) (own : Within S.I (y, 8))
    (input : InputAt G S (S.data y) s) (few' : l.length + 1 < 2 ^ 24)
    (cheap : ∀ tx ∈ txs, idCost G tx + addCost G V tx.body.outputs.val.length n ≤ e)
    (cheap' : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (top : r 2 = u 2 + 18446744073709551008#64) (thread : r 27 = G.thread)
    (at5 : r 5 = BitVec.ofNat 64 room) (at10 : r 10 = d) (at12 : r 12 = BitVec.ofNat 64 l.length)
    (at14 : r 14 = y) (at15 : r 15 = BitVec.ofNat 64 j)
    (next : ∀ q heap hs d room new,
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * room)]
        (n + outCount txs) (CoinTable.need txs height i (t, l) s.input.prevout).1 (places txs)
        txs.length heap →
      NeedKept u v b a height txs.length cap p heap →
      NeedAt G A d room (CoinTable.need txs height i (t, l) s.input.prevout).2 heap →
      NeedLoop (u 2) a txs.length i count j y heap →
      q 2 = u 2 + 18446744073709551008#64 → q 27 = G.thread → q 10 = d →
      q 11 = BitVec.ofNat 64 (CoinTable.need txs height i (t, l) s.input.prevout).2.length →
      q 12 = BitVec.ofNat 64 room → Leads G.p G.lib ⟨0x2f32b4#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f32da#64, r, m⟩ post := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, other, far,
    off, coins, ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨back, saved, saved', list', count', room', map', at_b⟩ := kept
  obtain ⟨most, index, place, inputs, -, -⟩ := loop
  have away' := away
  delta needWrites needHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  have own' : Within S.I (S.data y, 32) := input.own.part (by region)
  have shown' := input.shown
  go_run
  refine leads_placeHas (f := f) (n := txs.length) (b := hashKey s.input.prevout.txid) places_
    (now.input own') ((mine.join (other.join pool)).input own') ?map ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?key ?_ ?next
  case map =>
    refine places_.same map (mine.same (w := [(u 2 + 18446744073709551008#64, 192),
      (u 2 + 18446744073709551528#64, 40)]) ?_ ?_) <;> go_side
  case next =>
    go_next q heap ⟨pools, bytes, slot, value, answer⟩
    obtain ⟨mine, rest⟩ := pools.split
    have still := now.world.still
    have now : Now G S A (u 2 + 18446744073709551008#64) depth (needWrites (u 2))
      (needHolds (u 2) v b) new (k + e) heap := now.less (by region) (by region)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
    replace mine := mine.less (qs := needHolds (u 2) v b) (by region)
    replace rest := rest.less (qs := needHolds (u 2) v b) (by region)
    obtain ⟨other, pool⟩ := rest.split
    delta needWrites needHolds at *
    have kept : NeedKept u v b a height txs.length cap p heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have loop : NeedLoop (u 2) a txs.length i count j y heap := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have slice : NeedSlice (u 2) d room l.length heap := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory]
    have at_ : readLE heap (u 2 + 18446744073709551528#64) 8 = S.data y := by
      simp only [readMemory]
    have state : NeedState G S V M A (u 2) v b depth new (k + e) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t (places txs) txs.length heap := by
      refine ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, other,
        far, off, coins.same lib.maps fun s mem => bytes s (List.mem_append_right _
          (List.mem_append_right _ mem)), ⟨f, places_.same map fun s mem => bytes s
            (List.mem_append_left _ mem), at_f⟩, fun s mem => (fresh s mem).last (pool.held s mem)⟩
    replace list := list.same (bytes _ (List.mem_append_right _ (.head _)))
      (other.held _ (.head _))
    have look := at_f s.input.prevout.txid
    rw [look] at value answer
    go_run
    have load (none : origin txs i s.input.prevout = none) (q : Nat → Word)
        (top : q 2 = u 2 + 18446744073709551008#64) (thread : q 27 = G.thread) :
        Leads G.p G.lib ⟨0x2f3340#64, q, heap⟩ post := by
      have result : CoinTable.need txs height i (t, l) s.input.prevout =
          (t, if (t s.input.prevout).isSome then l else l ++ [s.input.prevout]) := by
        unfold CoinTable.need
        rw [none]
        dsimp only
        split <;> rfl
      rw [result] at next
      refine leads_needPush lib gl places_ (by omega) frame args view away' state kept list loop
        slice few' input at_ cheap' top thread fun q heap d room new state => next q heap hs d room
          new { state with coins := state.coins.grow lib.maps (Nat.le_add_right _ _) }
    cases place_ : places txs s.input.prevout.txid with
    | none =>
      rw [place_] at look
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [ite_eq_left (by decide)]
      exact load (by rw [origin, place_]; rfl) _ (by simp only [↓readPut]) (by simp only [↓readPut])
    | some c =>
      simp only [Option.map_some, Option.isSome_some, ite_true]
      obtain ⟨tx, one, -⟩ := places_find place_
      obtain ⟨lt', -⟩ := List.getElem?_eq_some_iff.mp one
      rw [place_] at value
      change readLE heap (q 10) 8 = BitVec.ofNat 64 c at value
      rw [ite_eq_right (by decide)]
      go_run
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
        refine leads_needAdd lib gl places_ rows at_bs few low deep frame args view block away'
          state kept list loop slice one (small tx mem) (cheap tx mem) ?_ ?_ ?_
          fun q heap hs new state => next q heap hs d room new { state with
            coins := state.coins.grow lib.maps (Nat.add_le_add_left (le_outCount mem) _) }
        all_goals simp only [↓readPut]
      · rw [ite_eq_left (order.mpr (by omega))]
        exact load (by rw [origin, place_, Option.bind_some, ite_eq_right early]) _
          (by simp only [↓readPut]) (by simp only [↓readPut])
  case key =>
    refine .trans (key_same (?_ : Same (S.data y, 32) S.start _)) (hashKey_at input.hash.value)
    exact fun x hit => (now.stores (by region)).world.still x (own' x hit)
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
