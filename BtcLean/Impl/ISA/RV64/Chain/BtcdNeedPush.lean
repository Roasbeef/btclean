import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedGrow

/-!
  # Outpoints that a view of btcd does not have yet on RV64

  Checked claims:
  * `leads_needPush`: `findInputsToFetch` appends the outpoint if the view has no entry for it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {n height : Nat} {p a v b d z y : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {g : Hash256 → Option Nat} {r : Nat → Word} {m : Memory} {s : SegwitInput}

set_option maxRecDepth 65536 in
/-- The outpoint is at `z`. The slice may move to a new array. -/
theorem leads_needPush {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places : PlaceLibrary G M) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 16))
    (view : Shown G.p.readable 8 (v, 8))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)])
    (state : NeedState G S V M A (u 2) v b depth new (k + e) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t g txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m) (list : NeedAt G A d room l m)
    (loop : NeedLoop (u 2) a txs.length i count j y m)
    (slice : NeedSlice (u 2) d room l.length m) (few : l.length + 1 < 2 ^ 24)
    (input : InputAt G S z s)
    (at_ : readLE m (u 2 + 18446744073709551528#64) 8 = z)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (top : r 2 = u 2 + 18446744073709551008#64) (thread : r 27 = G.thread)
    (next : ∀ q heap d room new,
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * room)] n t g
        txs.length heap →
      NeedKept u v b a height txs.length cap p heap →
      NeedAt G A d room (if (t s.input.prevout).isSome then l else l ++ [s.input.prevout]) heap →
      NeedLoop (u 2) a txs.length i count j y heap →
      q 2 = u 2 + 18446744073709551008#64 → q 27 = G.thread → q 10 = d →
      q 11 = BitVec.ofNat 64
        (if (t s.input.prevout).isSome then l else l ++ [s.input.prevout]).length →
      q 12 = BitVec.ofNat 64 room → Leads G.p G.lib ⟨0x2f32b4#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f3340#64, r, m⟩ post := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, other, far,
    off, coins, ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨back, saved, saved', list', count', room', map', at_b⟩ := kept
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  obtain ⟨data, len, cap'⟩ := slice
  delta needWrites needHolds at *
  have away' := away
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  have own : Within S.I (z, 36) := input.own.part (by region)
  have shown := input.shown
  go_run
  refine leads_hasCoin (o := s.input.prevout) lib.maps (now.input own)
    ((pool.join (mine.join other)).input own) coins ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?next
  case next =>
    go_next q heap ⟨pools, bytes, answer⟩
    obtain ⟨pool, others⟩ := pools.split
    have same := fun s mem => bytes s (List.mem_append_right hs mem)
    have still := now.world.still
    have now : Now G S A (u 2 + 18446744073709551008#64) depth (needWrites (u 2))
      (needHolds (u 2) v b) new (k + e) heap := now.less (by region) (by region)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
    replace pool := pool.less (qs := needHolds (u 2) v b) (by region)
    replace others := others.less (qs := needHolds (u 2) v b) (by region)
    delta needWrites needHolds at *
    replace list := list.same (same _ (List.mem_append_right _ (.head _)))
      (others.held _ (List.mem_append_right _ (.head _)))
    replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
    replace map := places.same map fun s mem => same s (List.mem_append_left _ mem)
    replace fresh := fun s mem => (fresh s mem).last (pool.held s mem)
    clear bytes same
    go_run
    cases some : (t s.input.prevout).isSome with
    | true =>
      simp only [some, ite_true] at answer next ⊢
      rw [ite_eq_right (by decide)]
      go_run 0x14c
      refine next _ heap d room new ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
        now.cheaper (Nat.le_add_right _ _), pool, others.split.1, others.split.2, far, off, coins,
        ⟨f, map, at_f⟩, fresh⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ list ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        ?_ ?_ ?_ ?_ ?_
      all_goals first | simp only [readMemory] | simp only [↓readPut]
    | false =>
      simp only [some, Bool.false_eq_true, ite_false] at answer next ⊢
      rw [ite_eq_left (by decide)]
      go_run 0x254
      have key := input.key still
      refine leads_name (fun mid => CoinCode G.p mid ∧
        Changes [(u 2 + 18446744073709551008#64, 192)] heap mid ∧
        Copy heap mid (u 2 + 18446744073709551092#64) z 36 ∧
        NeedKept u v b a height txs.length cap p mid ∧
        NeedLoop (u 2) a txs.length i count j y mid ∧ NeedSlice (u 2) d room l.length mid)
        ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, by region,
          copy_halves (n := 9) fun j lt => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ ?_
      · interval_cases j <;>
          simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory] <;>
            exact half_copied _ _
      case refine_19 =>
        clear jumps reads sigs scripts merkle sizes sanity code
        intro mid ⟨code, stores, copy, kept, loop, slice⟩
        have same := pool.same (by region) stores
        have same' := others.same (by region) stores
        obtain ⟨now, pools⟩ := now.commit (pool.join others) (stores.mono (by simp))
        obtain ⟨pool, others⟩ := pools.split
        refine leads_needAppend (d := d) (room := room) (l := l) (o := s.input.prevout) (e := e)
          lib gl places deep frame away' ⟨code, now, pool, others.split.1, others.split.2, far, off,
            coins.same lib.maps same, ⟨f, places.same map fun s mem => same' s
              (List.mem_append_left _ mem), at_f⟩, fun s mem => (fresh s mem).last
              (pool.held s mem)⟩ kept (list.same (same' _ (List.mem_append_right _ (.head _)))
            (others.held _ (List.mem_append_right _ (.head _)))) loop slice few
          ((keyAt_copy copy).trans key) cheap ?_ ?_ next
        all_goals simp only [↓readPut]
      all_goals simp only [readMemory]
  all_goals first | exact input.key still | go_side

end BtcLean.Impl.ISA.RV64.Chain
