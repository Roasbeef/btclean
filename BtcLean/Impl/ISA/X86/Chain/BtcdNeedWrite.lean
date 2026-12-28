import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.X86.Chain.NeedLoop
import BtcLean.Impl.ISA.X86.Chain.NeedSlice

/-!
  # Appending an outpoint in btcd's findInputsToFetch on x86-64

  Checked claims:
  * `leads_needWrite`: `findInputsToFetch` writes the outpoint behind the others.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given PlaceView copy_halves keyAt keyAt_copy same_off
  spendKey)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt outpoint_owned outpoint_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n cost cost' D : Nat} {p a v b d z : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ ms new ws : List (Word × Nat)} {depth k cap room i j count : Nat} {t : CoinTable}
  {l : List OutPoint} {pos : Hash256 → Option Nat} {r : Nat → Word} {m start : Memory}
  {o : OutPoint} {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The outpoint is in the frame. -/
theorem leads_needWrite {post : State → Prop} (lib : CoinRuntime G V)
    (places : PlaceLibrary G M)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (mid : Midway G 600 u start r m)
    (state : NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
      [(d, 36 * room)] n t pos txs.length m)
    (kept : NeedKept u v b a txs.length cap p m)
    (list : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l m)
    (loop : NeedLoop (u 4) a z txs.length i count j m) (more : l.length < room)
    (tmp : keyAt m (u 4 + 18446744073709551084#64) 36 = spendKey o) (at0 : r 0 = d)
    (at3 : r 3 = BitVec.ofNat 64 (l.length + 1)) (at1 : r 1 = BitVec.ofNat 64 room)
    (next : ∀ q g heap new,
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * room)] n t pos txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room (l ++ [o]) heap →
      NeedLoop (u 4) a z txs.length i count j heap → q 0 = d →
      q 3 = BitVec.ofNat 64 (l ++ [o]).length → q 1 = BitVec.ofNat 64 room →
      Leads G.p G.lib ⟨0x7c8203#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c834c#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other, far, off, coins,
    ⟨f, map, at_f⟩, fresh⟩ := state
  obtain ⟨saved₁, saved₂, list', count', room', map'⟩ := kept
  obtain ⟨most, index, place, inputs, number, cell⟩ := loop
  delta needWrites needHolds at *
  have ready' := ready
  xgo_resume 600
  xgo_run 765
  rw [outpoint_before]
  have hold : Away (d, 36 * room) _ := other.away _ (.head _)
  have part := outpoint_part d more list.small
  have own : Owned (reads G.p) (writes G.p) 4 _ := outpoint_owned more list.small list.cells
  have push := fun heap => list.push (heap := heap) (o := o) more
  generalize d + BitVec.ofNat 64 (36 * l.length) = y at *
  have free : Away (y, 36) [(u 4 + 18446744073709551008#64, 184),
      (u 4 + 18446744073709551520#64, 40), (u 4 + 18446744073709551608#64, 8), (u 4 + 8#64, 16),
      (u 4, 8), (v, 8), (b + 64#64, 4)] := fun s mem => apart_parts (hold s mem) part .refl
  xgo_run 419
  refine leads_name (fun last => CoinCode G last ∧ Changes [(y, 36)] m last ∧
    Copy m last y (u 4 + 18446744073709551084#64) 36) ⟨⟨sigs, scripts, merkle, sizes, code⟩,
      by region, by copy_halves 9⟩ ?_
  clear sigs scripts merkle sizes code
  intro last ⟨code, stores, copy⟩
  have slots : NeedKept u v b a txs.length cap p last := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have loops : NeedLoop (u 4) a z txs.length i count j last := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have back' : readLE last (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
  have saved' : readLE last (u 4 + 18446744073709551608#64) 8 = u 5 := by simp only [readMemory]
  have writes : Changes [(d, 36 * room)] m last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same (s : Word × Nat) (off : Apart s (y, 36)) : Same s m last := same_off stores
    (away_cons off away_nil)
  have same₁ : ∀ s ∈ hs, Same s m last := fun s mem => same s
    (apart_parts (far s mem _ (List.mem_append_right _ (.head _))) .refl part)
  have same₂ : ∀ s ∈ ms, Same s m last := fun s mem => same s
    (apart_parts (off s mem _ (.head _)) .refl part)
  obtain ⟨now, pools⟩ := now.commit (pool.join (mine.join other)) (writes.mono (by simp))
  have other := pools.split.2.split.2
  refine next _ _ last new ⟨code, now, pools.split.1, pools.split.2.split.1, other, far, off,
    coins.same lib.maps same₁, ⟨f, places.same map same₂, at_f⟩,
    fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ (by xgo_midway) slots
    (push last (fun s _ => same s) ((keyAt_copy copy).trans tmp)
      (list.made.last (other.held _ (.head _)))) loops ?_ ?_ ?_
  all_goals simp only [↓readPut]
  rw [List.length_append, List.length_singleton]

end BtcLean.Impl.ISA.X86.Chain
