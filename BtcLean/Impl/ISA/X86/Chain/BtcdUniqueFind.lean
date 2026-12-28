import BtcLean.Impl.ISA.RV64.Chain.Go.HashKey
import BtcLean.Impl.ISA.X86.Chain.UniqueState

/-!
  # The search for an id in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_uniqueFind`: the function rejects a block if the map already has the id.
    Otherwise it goes on at the call that adds the id.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go
  (Given SetView hashKey hashKey_at Held)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {a h fs : Word} {e N : Nat}
  {K : Finset (List (BitVec 8))} {more ms : List (Word × Nat)} {taken : Nat} {r : Nat → Word}
  {m : Memory} {f : Flags} {x : Hash256} {i : Word}

set_option maxRecDepth 65536 in
/-- The function looks for the id `x`, which is at `h`. -/
theorem leads_uniqueFind {post : State → Prop} (sets : SetLibrary G V) (room : SanityRoom G c)
    (state : UniqueState G S V c a N K more ms taken e r m)
    (index : readLE m (c.u 4 + 18446744073709551168#64) 8 = i)
    (mem : (h, 32) ∈ c.hs ++ more) (shown : Shown (reads G.p) 1 (h, 32))
    (value : Symbolic.Bytes m h x.bytes) (at0 : r 0 = h)
    (next : ∀ q g heap, UniqueState G S V c a N K more ms taken e q heap →
      readLE heap (c.u 4 + 18446744073709551168#64) 8 = i →
      readLE heap (c.u 4 + 18446744073709551472#64) 8 = h →
      Symbolic.Bytes heap h x.bytes →
      Leads G.p G.lib ⟨if hashKey x ∈ K then 0x7ca64e#64 else 0x7ca5c9#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca625#64, r, f, m, fs⟩ post := by
  obtain ⟨st, ⟨one_slot, two_slot⟩, pool, cross, map⟩ := state
  sanity_open room st
  have own : Held G.base (c.u 4 + 18446744073709551032#64) m (h, 32) := boxes.held _ mem
  have away := boxes.away _ mem
  xgo_run
  replace map : V.holds 0xa0fc20#64 (storeLE 8 (storeLE 8 m (c.u 4 + 18446744073709551472#64) h)
      (c.u 4 + 18446744073709551032#64) 0x7ca646#64) (c.u 4 + 18446744073709551560#64)
      (mapRanges (c.u 4) ++ ms) K taken := by
    unique_map sets pool map at [(c.u 4 + 18446744073709551472#64, 8),
      (c.u 4 + 18446744073709551032#64, 8)]
  refine leads_findBox sets now boxes pool cross (n := 32) (g := 272) (ps := mapRanges (c.u 4))
    (K := K) (c := taken) (b := hashKey x) ?inside ?type map ?stores ?link ?high ?forward ?low ?zero
    ?top ?thread ?deep ?clear ?sub ?use ?own ?key ?bytes ?shown ?far ?next
  case key => simpa only [↓readPut] using own
  case bytes =>
    simp only [↓readPut]
    exact hashKey_at (value.same (Hash256.length_val _) (by region))
  case next =>
    replace value := value.same (heap := storeLE 8 (storeLE 8 m (c.u 4 + 18446744073709551472#64) h)
      (c.u 4 + 18446744073709551032#64) 0x7ca646#64) (Hash256.length_val _) (by region)
    xgo_next q heap ⟨boxes, same, pool, map, found⟩
    replace value := value.same (Hash256.length_val _) (same _ (List.mem_append_right _ mem))
    by_cases dup : hashKey x ∈ K
    · rw [ite_eq_left dup] at found
      xgo_run
      rw [ite_eq_right (by rw [found]; decide)]
      have this g := next q g heap ⟨by xsanity_state, ⟨by xtx_fact, by xtx_fact⟩, pool, cross, map⟩
        (by xtx_fact) (by xtx_fact) value
      rw [ite_eq_left dup] at this
      exact this _
    · rw [ite_eq_right dup] at found
      xgo_run
      rw [ite_eq_left (by rw [found])]
      have this g := next q g heap ⟨by xsanity_state, ⟨by xtx_fact, by xtx_fact⟩, pool, cross, map⟩
        (by xtx_fact) (by xtx_fact) value
      rw [ite_eq_right dup] at this
      exact this _
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
