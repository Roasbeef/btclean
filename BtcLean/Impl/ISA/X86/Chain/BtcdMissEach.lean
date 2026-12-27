import BtcLean.Impl.ISA.RV64.Chain.BtcdMissEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled
import BtcLean.Impl.ISA.X86.Chain.Go.Then

/-!
  # The outpoints without an entry in btcd's fetchUtxos on x86-64

  Checked claims:
  * `leads_missEach`: `fetchUtxos` collects the outpoints of a list for which the view has no
    entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Given Now OutPointsAt Pool
  copy_halves keyAt keyAt_copy same_off same_trans spendKey)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt outPoints_words outpoint_owned outpoint_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation}
  {u : Nat → Word} {n depth k cost cost' D : Nat} {p d : Word} {bs : List Word} {txs : List Tx}
  {hs cs new ws : List (Word × Nat)} {t : CoinTable} {os : List OutPoint} {m start : Memory}
  {g : Flags} {fs : Word}

/-- What `fetchUtxos` writes. -/
abbrev missWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551456#64, 160), (x + 8#64, 40)]

/-- What it relies on. The view is at `v`. -/
abbrev missHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551456#64, 160), (x + 8#64, 40), (x, 8), (v, 8)]

/-- The state of the loop of `fetchUtxos`. The ranges `hs` have not changed since `m`. The ranges
`ks` are new. -/
structure MissState (G : Program) (S : Given) (A : Activation) (x v : Word) (depth : Nat)
    (new : List (Word × Nat)) (k : Nat) (hs ks : List (Word × Nat)) (m heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551456#64) depth (missWrites x) (missHolds x v) new k heap
  /-- The function owns the coins and the cache. -/
  pool : Pool G.base S A (x + 18446744073709551456#64) (missHolds x v) hs heap
  /-- It owns other ranges. -/
  other : Pool G.base S A (x + 18446744073709551456#64) (missHolds x v) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins and the cache have not changed. -/
  same : ∀ s ∈ hs, Same s m heap

/-- What the function keeps on its stack. -/
structure MissKept (u : Nat → Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = u 0
  /-- The cache. -/
  cache : readLE m (u 4 + 16#64) 8 = u 3
  /-- The array of the outpoints. -/
  list : readLE m (u 4 + 24#64) 8 = u 1
  /-- Their number. -/
  count : readLE m (u 4 + 32#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 0) 8 = p

/-- What the function keeps during the call: the place `z` of the outpoint and the slice. -/
structure MissSlots (x d z : Word) (i room len : Nat) (m : Memory) : Prop where
  /-- The number of the outpoint. -/
  index : readLE m (x + 18446744073709551584#64) 8 = BitVec.ofNat 64 i
  /-- The number of outpoints in the array. -/
  len : readLE m (x + 18446744073709551568#64) 8 = BitVec.ofNat 64 len
  /-- The capacity. -/
  cap : readLE m (x + 18446744073709551576#64) 8 = BitVec.ofNat 64 room
  /-- The array. -/
  data : readLE m (x + 18446744073709551592#64) 8 = d
  /-- The place of the outpoint. -/
  place : readLE m (x + 18446744073709551600#64) 8 = z

set_option maxRecDepth 65536 in
/-- The function stores one outpoint in the array and goes on at the loop. The outpoint is in the
frame. -/
theorem leads_missWrite {post : State → Prop} {q : Nat → Word} {heap : Memory} {i room : Nat}
    {l : List OutPoint} {o : OutPoint}
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(u 0, 8)] D cost) (big : 160 ≤ D)
    (mid : Midway G 152 u start q heap)
    (state : MissState G S ⟨u 4, ws, cost', start⟩ (u 4) (u 0) depth new k hs [(d, 36 * room)] m
      heap)
    (kept : MissKept u os.length p heap)
    (array : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap) (more : l.length < room)
    (index : readLE heap (u 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 i)
    (tmp : keyAt heap (u 4 + 18446744073709551532#64) 36 = spendKey o) (at0 : q 0 = d)
    (at3 : q 3 = BitVec.ofNat 64 (l.length + 1)) (at1 : q 1 = BitVec.ofNat 64 room)
    (next : ∀ q g heap,
      MissState G S ⟨u 4, ws, cost', start⟩ (u 4) (u 0) depth new k hs [(d, 36 * room)] m heap →
      Midway G 152 u start q heap → MissKept u os.length p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room (l ++ [o]) heap →
      q 1 = BitVec.ofNat 64 (i + 1) → q 2 = BitVec.ofNat 64 room →
      q 3 = BitVec.ofNat 64 (l ++ [o]).length → q 0 = d →
      Leads G.p G.lib ⟨0x7c0a81#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c0b4e#64, q, g, heap, fs⟩ post := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far, same⟩ := state
  obtain ⟨saved₁, saved₂, saved₃, count, map⟩ := kept
  delta missWrites missHolds at *
  have ready' := ready
  xgo_resume 152
  xgo_run 351
  rw [outpoint_before]
  have hold : Away (d, 36 * room) _ := other.away _ (.head _)
  have part := outpoint_part d more array.small
  have own : Owned (reads G.p) (writes G.p) 4 _ := outpoint_owned more array.small array.cells
  have push := fun heap => array.push (heap := heap) (o := o) more
  generalize d + BitVec.ofNat 64 (36 * l.length) = z at *
  have free : Away (z, 36) [(u 4 + 18446744073709551456#64, 160), (u 4 + 8#64, 40), (u 4, 8),
      (u 0, 8)] := fun s mem => apart_parts (hold s mem) part .refl
  xgo_run 129
  refine leads_name (fun last => CoinCode G last ∧ Changes [(z, 36)] heap last ∧
    Copy heap last z (u 4 + 18446744073709551532#64) 36) ⟨⟨sigs, scripts, merkle, sizes, code⟩,
      by region, by copy_halves 9⟩ ?_
  clear sigs scripts merkle sizes code
  intro last ⟨code, stores, copy⟩
  have slots : MissKept u os.length p last := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have back' : readLE last (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
  have saved' : readLE last (u 4 + 18446744073709551608#64) 8 = u 5 := by simp only [readMemory]
  have writes : Changes [(d, 36 * room)] heap last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same₁ (s : Word × Nat) (off : Apart s (z, 36)) : Same s heap last := same_off stores
    (away_cons off away_nil)
  obtain ⟨now, pools⟩ := now.commit (pool.join other) (writes.mono (by simp))
  refine next _ _ last ⟨code, now, pools.split.1, pools.split.2, far, fun s mem => same_trans
    (same s mem) (same₁ s (apart_parts (far s mem _ (.head _)) .refl part))⟩ (by xgo_midway) slots
    (push last (fun s _ => same₁ s) ((keyAt_copy copy).trans tmp)
      (array.made.last (pools.split.2.held _ (.head _)))) ?_ ?_ ?_ ?_
  all_goals simp only [↓readPut]
  · exact (BitVec.ofNat_add i 1).symm
  · rw [List.length_append, List.length_singleton]

set_option maxRecDepth 65536 in
/-- The function has looked for the outpoint at `z` in the view. -/
theorem leads_missNext {post : State → Prop} {q : Nat → Word} {heap : Memory} {i room : Nat}
    {l : List OutPoint} {o : OutPoint} {z : Word} {found : Bool}
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(u 0, 8)] D cost) (big : 160 ≤ D)
    (mid : Midway G 152 u start q heap)
    (state : MissState G S ⟨u 4, ws, cost', start⟩ (u 4) (u 0) depth new k hs [(d, 36 * room)] m
      heap)
    (kept : MissKept u os.length p heap)
    (array : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap)
    (more : l.length < room) (own : Within S.I (z, 36)) (shown : Shown (reads G.p) 4 (z, 36))
    (key : keyAt heap z 36 = spendKey o) (slots : MissSlots (u 4) d z i room l.length heap)
    (answer : (q 3).setWidth 8 = if found then 1#8 else 0#8)
    (next : ∀ q g heap l', l' = (if found then l else l ++ [o]) →
      MissState G S ⟨u 4, ws, cost', start⟩ (u 4) (u 0) depth new k hs [(d, 36 * room)] m heap →
      Midway G 152 u start q heap → MissKept u os.length p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l' heap →
      q 1 = BitVec.ofNat 64 (i + 1) → q 2 = BitVec.ofNat 64 room →
      q 3 = BitVec.ofNat 64 l'.length → q 0 = d →
      Leads G.p G.lib ⟨0x7c0a81#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c0ad8#64, q, g, heap, fs⟩ post := by
  have whole := state
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far, same⟩ := state
  have kept' := kept
  obtain ⟨saved₁, saved₂, saved₃, count, map⟩ := kept
  obtain ⟨index, len, cap, data, place⟩ := slots
  delta missWrites missHolds at *
  have ready' := ready
  xgo_resume 152
  have small := array.small
  xgo_run
  cases found with
  | true =>
    simp only [ite_true] at answer
    rw [answer, ite_eq_right (by decide)]
    xgo_run 129
    refine next _ _ heap l rfl whole (by xgo_midway) kept' array ?_ ?_ ?_ ?_ <;>
      simp only [↓readPut]
    exact (BitVec.ofNat_add i 1).symm
  | false =>
    simp only [Bool.false_eq_true, ite_false] at answer
    rw [answer, ite_eq_left rfl]
    xgo_run 294
    rw [← BitVec.ofNat_add]
    refine leads_name (fun mid => CoinCode G mid ∧
      Changes [(u 4 + 18446744073709551456#64, 160)] heap mid ∧
      Copy heap mid (u 4 + 18446744073709551532#64) z 36 ∧ MissKept u os.length p mid ∧
      readLE mid (u 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 i ∧
      readLE mid (u 4 + 18446744073709551592#64) 8 = d ∧
      readLE mid (u 4) 8 = readLE start (u 4) 8 ∧
      readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨sigs, scripts, merkle, sizes, code⟩, by region, by copy_halves 9,
        ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ ?onward
    case onward =>
      clear sigs scripts merkle sizes code
      intro mid ⟨code, stores, copy, kept, index, data, back, saved⟩
      have same₁ := (pool.join other).same (by region) stores
      obtain ⟨now, pools⟩ := now.commit (pool.join other) (stores.mono (by simp))
      have code₁ := code.coins
      xgo_run
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      xgo_run 334
      refine leads_missWrite (i := i) (room := room) (l := l) (o := o) ready' big (by xgo_midway)
        ⟨code, now, pools.split.1, pools.split.2, far, fun s mem => same_trans (same s mem)
          (same₁ s (List.mem_append_left _ mem))⟩ kept (array.same (same₁ _
            (List.mem_append_right _ (.head _))) (pools.split.2.held _ (.head _))) more index
        ((keyAt_copy copy).trans key) ?_ ?_ ?_ fun q g heap => next q g heap _ rfl
      all_goals simp only [↓readPut]
    all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The loop looks at the outpoints from the number `i` on. The array at `d` has enough room. -/
theorem leads_missEach {post : State → Prop} (lib : CoinRuntime G V)
    (list : OutPointsAt G.base S (u 1) os) (few : os.length < 2 ^ 31) (deep : G.deep ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(u 0, 8)] D cost) (big : 160 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (view : Shown (reads G.p) 8 (u 0, 8)) (coins : BlockCoins G.base S V m p bs txs hs t n)
    (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory), i + j = os.length →
    MissState G S ⟨u 4, ws, cost', start⟩ (u 4) (u 0) depth new k (hs ++ cs)
      [(d, 36 * os.length)] m heap →
    Midway G 152 u start q heap → MissKept u os.length p heap →
    NeedAt G.base ⟨u 4, ws, cost', start⟩ d os.length (t.missing (os.take i)) heap →
    q 1 = BitVec.ofNat 64 i → q 2 = BitVec.ofNat 64 os.length →
    q 3 = BitVec.ofNat 64 (t.missing (os.take i)).length → q 0 = d →
    (∀ q g heap,
      MissState G S ⟨u 4, ws, cost', start⟩ (u 4) (u 0) depth new k (hs ++ cs)
        [(d, 36 * os.length)] m heap →
      Midway G 152 u start q heap → MissKept u os.length p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d os.length (t.missing os) heap →
      q 2 = BitVec.ofNat 64 os.length → q 3 = BitVec.ofNat 64 (t.missing os).length → q 0 = d →
      Leads G.p G.lib ⟨0x7c0b85#64, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨0x7c0a81#64, q, g, heap, fs⟩ post := by
  induction j with
  | zero =>
    intro i q g heap eq state mid kept array at1 at2 at3 at0 done
    obtain rfl : i = os.length := by omega
    have code := state.code.coins
    have kept' := kept
    obtain ⟨-, -, -, count, -⟩ := kept
    rw [List.take_length] at array at3
    have from_ := mid
    obtain ⟨top, base, thread, low, high, forward, back, saved⟩ := mid
    xgo_run
    rw [ite_eq_left le_rfl]
    exact done _ _ _ state (by xgo_midway) kept' array (by simp only [↓readPut])
      (by simp only [↓readPut]) (by simp only [↓readPut])
  | succ j ih =>
    intro i q g heap eq state mid kept array at1 at2 at3 at0 done
    have lt : i < os.length := by omega
    obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far, same⟩ := state
    have kept' := kept
    obtain ⟨saved₁, saved₂, saved₃, count, map⟩ := kept
    delta missWrites missHolds at *
    have fits := t.missing_length os i
    have ready' := ready
    xgo_resume 152
    xgo_run 146
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 196
    simp only [index_outpoint]
    xgo_run
    obtain ⟨own, shown, -⟩ := list.at_ lt still
    have words : Shown (reads G.p) 4 _ := outPoints_words list lt
    have key (mid : Memory) (still : Still S.I S.start mid) := (list.at_ lt still).2.2
    generalize u 1 + BitVec.ofNat 64 (36 * i) = z at *
    have coins' : BlockCoins G.base S V heap p bs txs hs t n :=
      coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem)
    refine leads_hasCoin (o := os[i]) lib.maps (now.input own)
      ((pool.split.1.join (pool.split.2.join other)).input own) coins' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?key ?_ ?onward
    case onward =>
      xgo_next q heap ⟨pools, bytes, answer⟩
      have now : Now G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551456#64) depth
        (missWrites (u 4)) (missHolds (u 4) (u 0)) new k heap := now.less (by region) (by region)
          (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
      replace pools := pools.less (qs := missHolds (u 4) (u 0)) (by region)
      delta missWrites missHolds at *
      obtain ⟨pool, others⟩ := pools.split
      replace same : ∀ s ∈ hs ++ cs, Same s m heap := fun s mem => same_trans (same s mem)
        (bytes s (by simp only [List.mem_append] at mem ⊢; tauto))
      refine leads_missNext (i := i) (z := z) (o := os[i]) (os := os) (p := p) ready' big
        (by xgo_midway) ⟨⟨sigs, scripts, merkle, sizes, code⟩, now,
          pool.join others.split.1, others.split.2, far, same⟩
        ⟨?_, ?_, ?_, ?_, ?_⟩ (array.same (bytes _ (List.mem_append_right _
          (List.mem_append_right _ (.head _)))) (others.split.2.held _ (.head _))) (by omega) own
        words (key heap still) ⟨?_, ?_, ?_, ?_, ?_⟩ answer fun q g heap l' eq' => ?again
      case again =>
        rw [← t.missing_take lt] at eq'
        subst eq'
        exact fun state mid kept array at1 at2 at3 at0 =>
          ih (i + 1) q g heap (by omega) state mid kept array at1 at2 at3 at0 done
      all_goals simp only [readMemory]
    case key => exact key _ (now.stores (by region)).world.still
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
