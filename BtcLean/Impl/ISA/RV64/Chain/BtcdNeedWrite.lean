import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedPlaces
import BtcLean.Impl.ISA.RV64.Chain.NeedAt
import BtcLean.Impl.ISA.RV64.Chain.NeedLoop
import BtcLean.Impl.ISA.RV64.Chain.NeedSlice

/-!
  # Appending an outpoint in btcd's findInputsToFetch on RV64

  Checked claims:
  * `leads_needWrite`: `findInputsToFetch` writes the outpoint behind the others.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {n height : Nat} {p a v b d y : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {g : Hash256 → Option Nat} {r : Nat → Word} {m : Memory} {o : OutPoint}

/-- The place behind `c` outpoints. The program has counted one more. -/
theorem outpoint_place (d : Word) (c : Nat) :
    36#64 * (BitVec.ofNat 64 c + 1#64) + (18446744073709551580#64 + d) =
      d + BitVec.ofNat 64 (36 * c) := by
  rw [BitVec.ofNat_mul, BitVec.mul_add, show 36#64 * 1#64 = 36#64 by rfl, BitVec.add_assoc,
    ← BitVec.add_assoc 36#64, show 36#64 + 18446744073709551580#64 = 0#64 by rfl, BitVec.zero_add,
    BitVec.add_comm]

/-- An outpoint of the array can be written. -/
theorem outpoint_owned {read write : Word → Prop} (lt : i < room) (small : room < 2 ^ 32)
    (own : Owned read write 4 (d, 36 * room)) :
    Owned read write 4 (d + BitVec.ofNat 64 (36 * i), 36) := by
  have off : (BitVec.ofNat 64 (36 * i) - 0).toNat = 36 * i := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
    omega
  have near : (BitVec.ofNat 64 (36 * i) - 0).toNat + 36 ≤ 36 * room := by omega
  exact ⟨⟨aligned_of .add .base own.aligned rfl rfl (by omega), span_of .add .base near own.read⟩,
    span_of .add .base near own.write⟩

/-- Two outpoints of the array do not overlap. -/
theorem outpoint_apart {i j : Nat} (ne : i ≠ j) (lt : i < room) (lt' : j < room)
    (small : room < 2 ^ 32) :
    Apart (d + BitVec.ofNat 64 (36 * i), 36) (d + BitVec.ofNat 64 (36 * j), 36) := by
  have near {k : Nat} {x : Word} (lt : k < room)
      (hit : Hits (d + BitVec.ofNat 64 (36 * k), 36) x) :
      36 * k ≤ (x - d).toNat ∧ (x - d).toNat < 36 * k + 36 := by
    have hit : (x - (d + BitVec.ofNat 64 (36 * k))).toNat < 36 := hit
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 36 * k)
      (by omega)] at hit
    have := (x - d).isLt
    omega
  intro x one two
  have one := near lt one
  have two := near lt' two
  omega

/-- The array has one more outpoint. -/
theorem NeedAt.push {heap : Memory} (h : NeedAt G A d room l m) (more : l.length < room)
    (same : ∀ s, Part s (d, 36 * room) →
      Apart s (d + BitVec.ofNat 64 (36 * l.length), 36) → Same s m heap)
    (new : keyAt heap (d + BitVec.ofNat 64 (36 * l.length)) 36 = spendKey o)
    (made : Fresh G A.mem heap [] (d, 36 * room)) : NeedAt G A d room (l ++ [o]) heap where
  cells := h.cells
  keys i lt := by
    rw [List.length_append, List.length_singleton] at lt
    by_cases old : i < l.length
    · rw [List.getElem_append_left old, ← h.keys i old]
      exact key_same (same _ (outpoint_part d (by omega) h.small)
        (outpoint_apart (by omega) (by omega) more h.small))
    · obtain rfl : i = l.length := by omega
      simpa using new
  fits := by rw [List.length_append]; exact more
  small := h.small
  made := made

set_option maxRecDepth 65536 in
/-- The outpoint is in the frame. -/
theorem leads_needWrite {post : State → Prop} (lib : CoinRuntime G V)
    (places : PlaceLibrary G M)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)])
    (state : NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms
      [(d, 36 * room)] n t g txs.length m)
    (kept : NeedKept u v b a height txs.length cap p m) (list : NeedAt G A d room l m)
    (loop : NeedLoop (u 2) a txs.length i count j y m) (more : l.length < room)
    (tmp : keyAt m (u 2 + 18446744073709551092#64) 36 = spendKey o)
    (top : r 2 = u 2 + 18446744073709551008#64) (thread : r 27 = G.thread) (at10 : r 10 = d)
    (at11 : r 11 = BitVec.ofNat 64 l.length + 1#64)
    (at12 : r 12 = BitVec.ofNat 64 room)
    (next : ∀ q heap new,
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * room)] n t g
        txs.length heap →
      NeedKept u v b a height txs.length cap p heap → NeedAt G A d room (l ++ [o]) heap →
      NeedLoop (u 2) a txs.length i count j y heap →
      q 2 = u 2 + 18446744073709551008#64 → q 27 = G.thread → q 10 = d →
      q 11 = BitVec.ofNat 64 (l ++ [o]).length → q 12 = BitVec.ofNat 64 room →
      Leads G.p G.lib ⟨0x2f8b12#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f8c1c#64, r, m⟩ post := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, other, far,
    off, coins, ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨back, saved, saved', list', count', room', map', at_⟩ := kept
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  delta needWrites needHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  go_run 0x262
  rw [outpoint_place]
  have hold : Away (d, 36 * room) _ := other.away _ (.head _)
  have part := outpoint_part d more list.small
  have own := outpoint_owned more list.small list.cells
  have push := fun heap => list.push (heap := heap) (o := o) more
  generalize d + BitVec.ofNat 64 (36 * l.length) = z at *
  have free : Away (z, 36) [(u 2 + 18446744073709551008#64, 192),
      (u 2 + 18446744073709551528#64, 40), (u 2 + 8#64, 16), (v, 8), (b + 64#64, 4)] :=
    fun s mem => apart_parts (hold s mem) part .refl
  go_run 0x14a
  refine leads_name (fun last => CoinCode G.p last ∧ Changes [(z, 36)] m last ∧
    Copy m last z (u 2 + 18446744073709551092#64) 36) ⟨⟨jumps, reads, sigs,
      scripts, merkle, sizes, sanity, code⟩, by region, copy_halves (n := 9) fun j lt => ?_⟩ ?_
  · interval_cases j <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory] <;>
      exact half_copied _ _
  clear jumps reads sigs scripts merkle sizes sanity code
  intro last ⟨code, stores, copy⟩
  have slots : NeedKept u v b a height txs.length cap p last := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have loops : NeedLoop (u 2) a txs.length i count j y last := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have writes : Changes [(d, 36 * room)] m last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same (s : Word × Nat) (off : Apart s (z, 36)) : Same s m last := same_off stores
    (away_cons off away_nil)
  have same₁ : ∀ s ∈ hs, Same s m last := fun s mem => same s
    (apart_parts (far s mem _ (List.mem_append_right _ (.head _))) .refl part)
  have same₂ : ∀ s ∈ ms, Same s m last := fun s mem => same s
    (apart_parts (off s mem _ (.head _)) .refl part)
  obtain ⟨now, pools⟩ := now.commit (pool.join (mine.join other)) (writes.mono (by simp))
  have other := pools.split.2.split.2
  refine next _ last new ⟨code, now, pools.split.1, pools.split.2.split.1, other, far, off,
    coins.same lib.maps same₁, ⟨f, places.same map same₂, at_f⟩,
    fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ slots
    (push last (fun s _ => same s) ((keyAt_copy copy).trans tmp)
      (list.made.last (other.held _ (.head _)))) loops ?_ ?_ ?_ ?_ ?_
  all_goals simp only [↓readPut]
  rw [List.length_append, List.length_singleton, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Chain
