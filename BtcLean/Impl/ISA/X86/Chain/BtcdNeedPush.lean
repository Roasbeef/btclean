import BtcLean.Impl.ISA.X86.Chain.BtcdNeedGrow

/-!
  # Outpoints that a view of btcd does not have yet on x86-64

  Checked claims:
  * `leads_needPush`: `findInputsToFetch` appends the outpoint if the view has no entry for it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given InputAt Now PlaceView copy_halves keyAt_copy)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n height cost cost' D : Nat} {p a v b d y z : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new ws : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {pos : Hash256 → Option Nat} {r : Nat → Word} {m start : Memory}
  {s : SegwitInput} {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The outpoint is at `y`. The slice may move to a new array. -/
theorem leads_needPush {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places : PlaceLibrary G M) (deep : G.deep ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 16)) (view : Shown (reads G.p) 8 (v, 8))
    (mid : Midway G 600 u start r m)
    (state : NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new (k + e) p bs txs hs₀ hs
      ms [(d, 36 * room)] n t pos txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m)
    (list : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l m)
    (loop : NeedLoop (u 4) a z txs.length i count j m)
    (slice : NeedSlice (u 4) d room l.length m) (few : l.length + 1 < 2 ^ 24)
    (input : InputAt G.base S y s)
    (at_y : readLE m (u 4 + 18446744073709551520#64) 8 = y)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (next : ∀ q g heap d room new,
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * room)] n t pos txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room
        (if (t s.input.prevout).isSome then l else l ++ [s.input.prevout]) heap →
      NeedLoop (u 4) a z txs.length i count j heap → q 0 = d →
      q 3 = BitVec.ofNat 64
        (if (t s.input.prevout).isSome then l else l ++ [s.input.prevout]).length →
      q 1 = BitVec.ofNat 64 room → Leads G.p G.lib ⟨0x7c0da7#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c0e95#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other, far, off, coins,
    ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨saved₁, saved₂, list', count', room', map', at_b⟩ := kept
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  obtain ⟨data, len, cap'⟩ := slice
  delta needWrites needHolds at *
  have ready' := ready
  xgo_resume 600
  have own : Within S.I (y, 36) := input.own.part (by region)
  have shown : Shown (reads G.p) 8 _ := input.shown
  xgo_run
  refine leads_hasCoin (o := s.input.prevout) lib.maps (now.input own)
    ((pool.join (mine.join other)).input own) coins ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?key ?_ ?onward
  case onward =>
    xgo_next q heap ⟨pools, bytes, answer⟩
    obtain ⟨pool, others⟩ := pools.split
    have same := fun s mem => bytes s (List.mem_append_right hs mem)
    have now : Now G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551008#64) depth
      (needWrites (u 4)) (needHolds (u 4) v b) new (k + e) heap := now.less (by region)
        (by region) (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
    replace pool := pool.less (qs := needHolds (u 4) v b) (by region)
    replace others := others.less (qs := needHolds (u 4) v b) (by region)
    delta needWrites needHolds at *
    replace list := list.same (same _ (List.mem_append_right _ (.head _)))
      (others.held _ (List.mem_append_right _ (.head _)))
    replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
    replace map := places.same map fun s mem => same s (List.mem_append_left _ mem)
    replace fresh := fun s mem => (fresh s mem).last (pool.held s mem)
    clear bytes same
    xgo_run
    cases some : (t s.input.prevout).isSome with
    | true =>
      simp only [some, ite_true] at answer next ⊢
      rw [answer, ite_eq_right (by decide)]
      xgo_run 423
      refine next _ _ heap d room new ⟨⟨sigs, scripts, merkle, sizes, code⟩,
        now.cheaper (Nat.le_add_right _ _), pool, others.split.1, others.split.2, far, off, coins,
        ⟨f, map, at_f⟩, fresh⟩ (by xgo_midway) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ list
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
      all_goals first | simp only [readMemory] | simp only [↓readPut]
    | false =>
      simp only [some, Bool.false_eq_true, ite_false] at answer next ⊢
      rw [answer, ite_eq_left rfl]
      xgo_run 763
      have key := input.key still
      refine leads_name (fun mid => CoinCode G mid ∧
        Changes [(u 4 + 18446744073709551008#64, 184)] heap mid ∧
        Copy heap mid (u 4 + 18446744073709551084#64) y 36 ∧
        NeedKept u v b a height txs.length cap p mid ∧
        NeedLoop (u 4) a z txs.length i count j mid ∧ NeedSlice (u 4) d room l.length mid ∧
        readLE mid (u 4) 8 = readLE start (u 4) 8 ∧
        readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
        ⟨⟨sigs, scripts, merkle, sizes, code⟩, by region, by copy_halves 9,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ ?named
      case named =>
        clear sigs scripts merkle sizes code
        intro mid ⟨code, stores, copy, kept, loop, slice, back, saved⟩
        have same := pool.same (by region) stores
        have same' := others.same (by region) stores
        obtain ⟨now, pools⟩ := now.commit (pool.join others) (stores.mono (by simp))
        obtain ⟨pool, others⟩ := pools.split
        exact leads_needAppend (d := d) (room := room) (l := l) (o := s.input.prevout) (e := e)
          lib gl places deep ready' big (by xgo_midway) ⟨code, now, pool, others.split.1,
            others.split.2, far, off, coins.same lib.maps same, ⟨f, places.same map fun s mem =>
              same' s (List.mem_append_left _ mem), at_f⟩, fun s mem => (fresh s mem).last
              (pool.held s mem)⟩ kept (list.same (same' _ (List.mem_append_right _ (.head _)))
            (others.held _ (List.mem_append_right _ (.head _)))) loop slice few
          ((keyAt_copy copy).trans key) cheap next
      all_goals simp only [readMemory]
  case key =>
    simp only [↓readPut]
    exact input.key (now.stores (by region)).world.still
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
