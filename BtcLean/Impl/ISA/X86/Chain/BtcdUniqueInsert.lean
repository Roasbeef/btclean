import BtcLean.Impl.ISA.RV64.Chain.Go.HashKey
import BtcLean.Impl.ISA.X86.Chain.UniqueState

/-!
  # Adding an id in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_uniqueInsert`: the function adds the id to the map and goes on with the next
    transaction.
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
/-- The function adds the id `x`, which is at `h`. -/
theorem leads_uniqueInsert {post : State → Prop} (sets : SetLibrary G V) (room : SanityRoom G c)
    (few : K.card < N) (state : UniqueState G S V c a N K more ms taken e r m)
    (index : readLE m (c.u 4 + 18446744073709551168#64) 8 = i)
    (slot : readLE m (c.u 4 + 18446744073709551472#64) 8 = h)
    (mem : (h, 32) ∈ c.hs ++ more) (shown : Shown (reads G.p) 1 (h, 32))
    (value : Symbolic.Bytes m h x.bytes)
    (next : ∀ ms taken q g heap,
      UniqueState G S V c a N (insert (hashKey x) K) more ms taken e q heap → q 0 = i + 1#64 →
      Leads G.p G.lib ⟨0x7ca5f2#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca5c9#64, r, f, m, fs⟩ post := by
  obtain ⟨st, ⟨one_slot, two_slot⟩, pool, cross, map⟩ := state
  sanity_open room st
  have own : Held G.base (c.u 4 + 18446744073709551032#64) m (h, 32) := boxes.held _ mem
  have away := boxes.away _ mem
  xgo_run
  replace map : V.holds 0xa0fc20#64 (storeLE 8 m (c.u 4 + 18446744073709551032#64) 0x7ca5e5#64)
      (c.u 4 + 18446744073709551560#64) (mapRanges (c.u 4) ++ ms) K taken := by
    unique_map sets pool map at [(c.u 4 + 18446744073709551032#64, 8)]
  refine leads_insertBox sets now boxes pool cross (n := 32) (g := 272) (ps := mapRanges (c.u 4))
    (K := K) (c := taken) (b := hashKey x) ?inside ?type map few ?stores ?link ?high ?forward ?low
    ?zero ?top ?thread ?deep ?clear ?sub ?use ?key ?bytes ?shown ?far ?near ?nearer ?next
  case key => simpa only [↓readPut] using own
  case bytes =>
    simp only [↓readPut]
    exact hashKey_at (value.same (Hash256.length_val _) (by region))
  case nearer =>
    simp only [↓readPut]
    exact fun s one => (cross s one _ (List.mem_append_right _ mem)).symm
  case next =>
    intro ms' taken'
    xgo_next q heap ⟨boxes, pool, cross, map, elem⟩
    xgo_run 1618
    exact next ms' taken' _ _ _ ⟨by xsanity_state, ⟨by xtx_fact, by xtx_fact⟩, pool, cross, map⟩
      (by xtx_fact)
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
