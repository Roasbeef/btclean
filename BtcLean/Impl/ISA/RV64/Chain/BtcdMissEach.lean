import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.RV64.Chain.CoinExtend

/-!
  # The outpoints without an entry in btcd's fetchUtxos on RV64

  Checked claims:
  * `leads_missEach`: `fetchUtxos` collects the outpoints of a list for which the view has no
    entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation}
  {u : Nat → Word} {n depth k : Nat} {p v a d x : Word} {bs : List Word} {txs : List Tx}
  {hs cs ks new : List (Word × Nat)} {t : CoinTable} {os : List OutPoint} {m : Memory}

/-- The program can read an outpoint of a list as words. -/
theorem outPoints_words {i : Nat} (h : OutPointsAt G S d os) (lt : i < os.length) :
    Shown G.p.readable 4 (d + BitVec.ofNat 64 (36 * i), 36) := by
  have few := h.few
  have off : (BitVec.ofNat 64 (36 * i) - 0).toNat = 36 * i := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
    omega
  exact ⟨aligned_of .add .base h.shown.aligned rfl rfl (by omega),
    span_of .add .base (by omega) h.shown.read⟩

/-- What `fetchUtxos` writes. -/
abbrev missWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551456#64, 160), (x + 8#64, 40)]

/-- What it relies on. The view is at `v`. -/
abbrev missHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551456#64, 160), (x + 8#64, 40), (v, 8)]

/-- The state of the loop of `fetchUtxos`. The ranges `hs` have not changed since `m`. The ranges
`ks` are new. -/
structure MissState (G : Program) (S : Given) (A : Activation) (x v : Word) (depth : Nat)
    (new : List (Word × Nat)) (k : Nat) (hs ks : List (Word × Nat)) (m heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551456#64) depth (missWrites x) (missHolds x v) new k heap
  /-- The function owns the coins and the cache. -/
  pool : Pool G S A (x + 18446744073709551456#64) (missHolds x v) hs heap
  /-- It owns other ranges. -/
  other : Pool G S A (x + 18446744073709551456#64) (missHolds x v) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins and the cache have not changed. -/
  same : ∀ s ∈ hs, Same s m heap

/-- What the function keeps on its stack. -/
structure MissKept (u : Nat → Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551456#64) 8 = u 1
  /-- The view. -/
  view : readLE m (u 2 + 8#64) 8 = u 10
  /-- The cache. -/
  cache : readLE m (u 2 + 16#64) 8 = u 11
  /-- The array of the outpoints. -/
  list : readLE m (u 2 + 24#64) 8 = u 12
  /-- Their number. -/
  count : readLE m (u 2 + 32#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 10) 8 = p

/-- What the function keeps during the call: the place `z` of the outpoint and the slice. -/
structure MissSlots (x d z : Word) (i room len : Nat) (m : Memory) : Prop where
  /-- The number of the outpoint. -/
  index : readLE m (x + 18446744073709551592#64) 8 = BitVec.ofNat 64 i
  /-- The number of outpoints in the array. -/
  len : readLE m (x + 18446744073709551576#64) 8 = BitVec.ofNat 64 len
  /-- The capacity. -/
  cap : readLE m (x + 18446744073709551584#64) 8 = BitVec.ofNat 64 room
  /-- The array. -/
  data : readLE m (x + 18446744073709551600#64) 8 = d
  /-- The place of the outpoint. -/
  place : readLE m (x + 18446744073709551608#64) 8 = z

set_option maxRecDepth 65536 in
/-- The function stores one outpoint in the array and goes on at the loop. The outpoint is in the
frame. -/
theorem leads_missWrite {post : State → Prop} {q : Nat → Word} {heap : Memory} {i room : Nat}
    {l : List OutPoint} {o : OutPoint}
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551456#64, 160))
    (away : Separate (missWrites (u 2)) [(u 10, 8)])
    (state : MissState G S A (u 2) (u 10) depth new k hs [(d, 36 * room)] m heap)
    (kept : MissKept u os.length p heap) (array : NeedAt G A d room l heap)
    (more : l.length < room)
    (index : readLE heap (u 2 + 18446744073709551592#64) 8 = BitVec.ofNat 64 i)
    (tmp : keyAt heap (u 2 + 18446744073709551540#64) 36 = spendKey o)
    (top : q 2 = u 2 + 18446744073709551456#64) (thread : q 27 = G.thread) (at10 : q 10 = d)
    (at11 : q 11 = BitVec.ofNat 64 l.length + 1#64) (at12 : q 12 = BitVec.ofNat 64 room)
    (next : ∀ q heap,
      MissState G S A (u 2) (u 10) depth new k hs [(d, 36 * room)] m heap →
      MissKept u os.length p heap → NeedAt G A d room (l ++ [o]) heap →
      q 2 = u 2 + 18446744073709551456#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 (i + 1) →
      q 6 = BitVec.ofNat 64 room → q 7 = BitVec.ofNat 64 (l ++ [o]).length → q 10 = d →
      Leads G.p G.lib ⟨0x2f303e#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f30f4#64, q, heap⟩ post := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, other, far,
    same⟩ := state
  obtain ⟨back, saved, saved', list', count, map⟩ := kept
  delta missWrites missHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  go_run 0x132
  rw [outpoint_place]
  have hold : Away (d, 36 * room) _ := other.away _ (.head _)
  have part := outpoint_part d more array.small
  have own := outpoint_owned more array.small array.cells
  have push := fun heap => array.push (heap := heap) (o := o) more
  generalize d + BitVec.ofNat 64 (36 * l.length) = z at *
  have free : Away (z, 36) [(u 2 + 18446744073709551456#64, 160), (u 2 + 8#64, 40), (u 10, 8)] :=
    fun s mem => apart_parts (hold s mem) part .refl
  go_run 0x6e
  refine leads_name (fun last => CoinCode G.p last ∧ Changes [(z, 36)] heap last ∧
    Copy heap last z (u 2 + 18446744073709551540#64) 36) ⟨⟨jumps, reads, sigs,
      scripts, merkle, sizes, sanity, code⟩, by region, copy_halves (n := 9) fun j lt => ?_⟩ ?_
  · interval_cases j <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory] <;>
      exact half_copied _ _
  clear jumps reads sigs scripts merkle sizes sanity code
  intro last ⟨code, stores, copy⟩
  have slots : MissKept u os.length p last := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have writes : Changes [(d, 36 * room)] heap last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same₁ (s : Word × Nat) (off : Apart s (z, 36)) : Same s heap last := same_off stores
    (away_cons off away_nil)
  obtain ⟨now, pools⟩ := now.commit (pool.join other) (writes.mono (by simp))
  refine next _ last ⟨code, now, pools.split.1, pools.split.2, far, fun s mem => same_trans
    (same s mem) (same₁ s (apart_parts (far s mem _ (.head _)) .refl part))⟩ slots
    (push last (fun s _ => same₁ s) ((keyAt_copy copy).trans tmp)
      (array.made.last (pools.split.2.held _ (.head _)))) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [↓readPut]
  · rw [BitVec.ofNat_add]
  · rw [List.length_append, List.length_singleton, BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- The function has looked for the outpoint at `z` in the view. -/
theorem leads_missNext {post : State → Prop} {q : Nat → Word} {heap : Memory} {i room : Nat}
    {l : List OutPoint} {o : OutPoint} {z : Word} {found : Bool}
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551456#64, 160))
    (away : Separate (missWrites (u 2)) [(u 10, 8)])
    (state : MissState G S A (u 2) (u 10) depth new k hs [(d, 36 * room)] m heap)
    (kept : MissKept u os.length p heap) (array : NeedAt G A d room l heap)
    (more : l.length < room) (own : Within S.I (z, 36)) (shown : Shown G.p.readable 4 (z, 36))
    (key : keyAt heap z 36 = spendKey o) (slots : MissSlots (u 2) d z i room l.length heap)
    (answer : q 11 = if found then 1#64 else 0#64)
    (top : q 2 = u 2 + 18446744073709551456#64) (thread : q 27 = G.thread)
    (next : ∀ q heap l', l' = (if found then l else l ++ [o]) →
      MissState G S A (u 2) (u 10) depth new k hs [(d, 36 * room)] m heap →
      MissKept u os.length p heap → NeedAt G A d room l' heap →
      q 2 = u 2 + 18446744073709551456#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 (i + 1) →
      q 6 = BitVec.ofNat 64 room → q 7 = BitVec.ofNat 64 l'.length → q 10 = d →
      Leads G.p G.lib ⟨0x2f303e#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f306e#64, q, heap⟩ post := by
  have whole := state
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, other, far,
    same⟩ := state
  have kept' := kept
  obtain ⟨back, saved, saved', list', count, map⟩ := kept
  obtain ⟨index, len, cap, data, place⟩ := slots
  have away' := away
  delta missWrites missHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  have small := array.small
  go_run
  cases found with
  | true =>
    simp only [ite_true]
    rw [ite_eq_right (by decide)]
    go_run 0x6e
    refine next _ heap l rfl whole kept' array ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [↓readPut]
    rw [BitVec.ofNat_add]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by decide)]
    go_run
    rw [ite_eq_right (by
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega)]
    go_run 0x124
    refine leads_name (fun mid => CoinCode G.p mid ∧
      Changes [(u 2 + 18446744073709551456#64, 160)] heap mid ∧
      Copy heap mid (u 2 + 18446744073709551540#64) z 36 ∧ MissKept u os.length p mid ∧
      readLE mid (u 2 + 18446744073709551592#64) 8 = BitVec.ofNat 64 i)
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, by region,
        copy_halves (n := 9) fun j lt => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ ?_
    · interval_cases j <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory] <;>
          exact half_copied _ _
    case refine_9 =>
      clear jumps reads sigs scripts merkle sizes sanity code
      intro mid ⟨code, stores, copy, kept, index⟩
      have same₁ := (pool.join other).same (by region) stores
      obtain ⟨now, pools⟩ := now.commit (pool.join other) (stores.mono (by simp))
      refine leads_missWrite (i := i) (room := room) (l := l) (o := o) frame away' ⟨code, now,
        pools.split.1, pools.split.2, far, fun s mem => same_trans (same s mem) (same₁ s
          (List.mem_append_left _ mem))⟩ kept (array.same (same₁ _ (List.mem_append_right _
            (.head _))) (pools.split.2.held _ (.head _))) more index
        ((keyAt_copy copy).trans key) ?_ ?_ ?_ ?_ ?_ fun q heap => next q heap _ rfl
      all_goals simp only [↓readPut]
    all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The loop looks at the outpoints from the number `i` on. The array at `d` has enough room. -/
theorem leads_missEach {post : State → Prop} (lib : CoinRuntime G V)
    (list : OutPointsAt G S (u 12) os) (few : os.length < 2 ^ 31) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551456#64, 160))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (u 10, 8))
    (away : Separate (missWrites (u 2)) [(u 10, 8)])
    (coins : BlockCoins G S V m p bs txs hs t n) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory), i + j = os.length →
    MissState G S A (u 2) (u 10) depth new k (hs ++ cs) [(d, 36 * os.length)] m heap →
    MissKept u os.length p heap → NeedAt G A d os.length (t.missing (os.take i)) heap →
    q 2 = u 2 + 18446744073709551456#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 i →
    q 6 = BitVec.ofNat 64 os.length → q 7 = BitVec.ofNat 64 (t.missing (os.take i)).length →
    q 10 = d →
    (∀ q heap,
      MissState G S A (u 2) (u 10) depth new k (hs ++ cs) [(d, 36 * os.length)] m heap →
      MissKept u os.length p heap → NeedAt G A d os.length (t.missing os) heap →
      q 2 = u 2 + 18446744073709551456#64 → q 27 = G.thread →
      q 6 = BitVec.ofNat 64 os.length → q 7 = BitVec.ofNat 64 (t.missing os).length →
      q 10 = d → Leads G.p G.lib ⟨0x2f3150#64, q, heap⟩ post) →
    Leads G.p G.lib ⟨0x2f303e#64, q, heap⟩ post := by
  induction j with
  | zero =>
    intro i q heap eq state kept array top thread at5 at6 at7 at10 done
    obtain rfl : i = os.length := by omega
    have code := state.code.coins
    have kept' := kept
    obtain ⟨-, -, -, -, count, -⟩ := kept
    rw [List.take_length] at array at7
    go_run
    rw [ite_eq_left le_rfl]
    exact done _ _ state kept' array top thread at6 at7 at10
  | succ j ih =>
    intro i q heap eq state kept array top thread at5 at6 at7 at10 done
    have lt : i < os.length := by omega
    have whole := state
    obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, other, far,
      same⟩ := state
    have kept' := kept
    obtain ⟨back, saved, saved', list', count, map⟩ := kept
    have away' := away
    delta missWrites missHolds at *
    obtain ⟨clear, clear', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear'
    have fits := t.missing_length os i
    have still := now.world.still
    have skirts := now.skirts
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run
    simp only [← BitVec.ofNat_mul] at jumps reads sigs scripts merkle sizes sanity code ⊢
    obtain ⟨own, shown, -⟩ := list.at_ lt still
    have words := outPoints_words list lt
    have key (mid : Memory) (still : Still S.I S.start mid) := (list.at_ lt still).2.2
    generalize u 12 + BitVec.ofNat 64 (36 * i) = z at *
    have coins' : BlockCoins G S V heap p bs txs hs t n :=
      coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem)
    refine leads_hasCoin (o := os[i]) lib.maps (now.input own)
      ((pool.split.1.join (pool.split.2.join other)).input own) (coins'.same lib.maps ?same) ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?key ?_ ?next
    case next =>
      go_next q heap ⟨pools, bytes, answer⟩
      have still := now.world.still
      have now : Now G S A (u 2 + 18446744073709551456#64) depth (missWrites (u 2))
        (missHolds (u 2) (u 10)) new k heap := now.less (by region) (by region)
          (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
      replace pools := pools.less (qs := missHolds (u 2) (u 10)) (by region)
      delta missWrites missHolds at *
      obtain ⟨pool, others⟩ := pools.split
      replace same : ∀ s ∈ hs ++ cs, Same s m heap := fun s mem => same_trans (same s mem)
        (bytes s (by simp only [List.mem_append] at mem ⊢; tauto))
      refine leads_missNext (i := i) (z := z) (o := os[i]) (os := os) (p := p) frame away'
        ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now,
          pool.join others.split.1, others.split.2, far, same⟩
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (array.same (bytes _ (List.mem_append_right _
          (List.mem_append_right _ (.head _)))) (others.split.2.held _ (.head _))) (by omega) own
        ?_ (key heap still) ⟨?_, ?_, ?_, ?_, ?_⟩ answer ?_ ?_ fun q heap l' eq' => ?_
      case refine_15 =>
        rw [← t.missing_take lt] at eq'
        subst eq'
        exact fun state kept array top thread at5 at6 at7 at10 =>
          ih (i + 1) q heap (by omega) state kept array top thread at5 at6 at7 at10 done
      all_goals first | assumption | simp only [readMemory]
    case same =>
      exact pool.split.1.same (w := [(u 2 + 18446744073709551456#64, 160)]) (by region) (by region)
    case key => exact key _ (now.stores (by region)).world.still
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
