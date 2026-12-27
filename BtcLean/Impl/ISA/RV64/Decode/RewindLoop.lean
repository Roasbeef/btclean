import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Decode.ChunkList
import BtcLean.Impl.ISA.RV64.Decode.PutChunk
import BtcLean.Impl.ISA.RV64.Decode.RewindEnd

/-!
  # The loop over the chunks in the function rewindSlow of btcd on RV64

  Checked claims:

  * `leads_rewindLoop`: the function gives all chunks but the last one away.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {pool : Nat → Word} {a : Word}

/-- The ranges that the function writes. -/
abbrev rewindRanges (r : Nat → Word) (a : Word) (s : Arena) : List (Word × Nat) :=
  [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8), (a, 72), (s.array, 8 * s.room)]

/-- The ranges that the function relies on. -/
abbrev rewindHeld (r : Nat → Word) (a : Word) (s : Arena) (c : Chunk) : List (Word × Nat) :=
  [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8), (a, 72), (s.array, 8 * s.room),
    (c.box, 24), (c.data, c.size)]

set_option maxRecDepth 65536 in
/-- The function has given `j` chunks away. The chunks `cs` and the last chunk
are left. -/
theorem leads_rewindLoop (rt : Runtime G) (pools : ScriptPools G pool)
    (gl : PoolGlobals G S pool) {rs l : List (Word × Nat)} {cost' : Nat} {m₀ m₁ : Memory}
    (ready : Ready G S r m₀ rs l (G.deep + 80 + 120) cost') {s : Arena} {front : List Chunk}
    {c : Chunk} (arena : ArenaAt G m₁ a s) (all : s.chunks = front ++ [c])
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (one : Apart (r 2 + 18446744073709551496#64, 120) (a, 72))
    (two : Apart (r 2 + 18446744073709551496#64, 120) (s.array, 8 * s.room))
    (three : Apart (a, 72) (s.array, 8 * s.room)) (four : Apart (a, 72) (c.box, 24))
    (five : Apart (s.array, 8 * s.room) (c.box, 24))
    (eight : Apart (r 2 + 18446744073709551496#64, 120) (c.box, 24))
    (seven : Apart (r 2 + 8#64, 8) (s.array, 8 * s.room))
    (cs : List Chunk) :
    ∀ (j : Nat) (u : Nat → Word) (m heap : Memory) (ws : List (Word × Nat)) (cost k : Nat),
      Linked G.p BtcdJumpsRV64.image heap → Linked G.p BtcdDecodeRV64.image heap →
      Now G S ⟨r 2, ws, cost, m⟩ (r 2 + 18446744073709551496#64) (G.deep + 80)
        (rewindRanges r a s) (rewindHeld r a s c) [] k heap →
      Pool G S ⟨r 2, ws, cost, m⟩ (r 2 + 18446744073709551496#64) (rewindHeld r a s c)
        (chunkRanges cs) heap →
      (chunkRanges cs).Pairwise Apart → (∀ t ∈ chunkRanges cs, Off G t) →
      (∀ x ∈ cs, ∃ i, ChunkAt G heap x i) → (∃ i, ChunkAt G heap c i) →
      BoxesAt heap (s.array + BitVec.ofNat 64 (8 * j)) cs → j + cs.length = front.length →
      2 * G.fee * cs.length ≤ k → Same (a, 72) m₁ heap →
      readLE heap (r 2 + 18446744073709551496#64) 8 = r 1 →
      readLE heap (r 2 + 18446744073709551592#64) 8 = BitVec.ofNat 64 (front.length + 1) →
      readLE heap (r 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 front.length →
      readLE heap (r 2 + 18446744073709551600#64) 8 = c.box →
      readLE heap (r 2 + 8#64) 8 = a → u 2 = r 2 + 18446744073709551496#64 → u 27 = G.thread →
      u 5 = BitVec.ofNat 64 front.length → u 6 = c.box →
      u 7 = s.array + BitVec.ofNat 64 (8 * j) → u 8 = BitVec.ofNat 64 (front.length + 1) →
      u 9 = BitVec.ofNat 64 j → u 10 = a →
      Leads G.p G.lib ⟨btcdRV64ArenaRewindBase + 144#64, u, heap⟩
        (Gave G ⟨btcdRV64ArenaRewindBase, r, m⟩ ws (chunkRanges cs) cost fun _ heap =>
          ArenaAt G heap a { s with chunks := [c] }) := by
  have barrier := rt.flag
  have self := arena.self
  have slots := arena.slots
  have few := arena.few
  have fit := arena.fit
  rw [all, List.length_append, List.length_singleton] at fit
  have shift (j : Nat) : BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (8 * j) := by
    rw [Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
  induction cs with
  | nil =>
    intro j u m heap ws cost k jumps code now owned _ _ _ chunk _ eq paid keep back size place slot
      arg u2 u27 u5 u6 u7 u8 u9 u10
    rw [List.length_nil, Nat.add_zero] at eq
    subst eq
    obtain ⟨i, chunk⟩ := chunk
    have ptr := (keep.read (by region)).trans arena.ptr
    have count := (keep.read (by region)).trans arena.count
    rw [all, List.length_append, List.length_singleton] at count
    go_rest 120
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    rw [shift, BitVec.add_comm _ s.array]
    go_meet 0x29cc60 [6 ↦ c.box, 7 ↦ s.array + BitVec.ofNat 64 (8 * front.length),
      8 ↦ BitVec.ofNat 64 (front.length + 1), 9 ↦ BitVec.ofNat 64 front.length, 10 ↦ a,
      15 ↦ s.array + BitVec.ofNat 64 (8 * front.length)] with q heap₁
    go_run
    rw [← BitVec.ofNat_add, ite_eq_left ((count_le (by omega) (by omega)).mpr le_rfl)]
    refine Leads.mono (leads_rewindEnd rt jumps code ready (now.stores ?_) arena ?_ all
      (chunk.same ?_) one two three four five ?_ ?_ ?_ ?_ ?_) fun _ h => Returned.gave h _
    · region
    · have same : Same (a, 72) heap (storeLE 8 heap₁
          (s.array + BitVec.ofNat 64 (8 * front.length)) 0#64) := by region
      exact fun x hit => (same x hit).trans (keep x hit)
    · region
    all_goals rv_fact
  | cons e cs ih =>
    intro j u m heap ws cost k jumps code now owned pairs far chunks chunk boxes eq paid keep back
      size place slot arg u2 u27 u5 u6 u7 u8 u9 u10
    rw [List.length_cons] at eq paid
    have ptr := (keep.read (by region)).trans arena.ptr
    have count := (keep.read (by region)).trans arena.count
    rw [all, List.length_append, List.length_singleton] at count
    go_rest 120
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    rw [ite_eq_right (by bv_omega)]
    obtain ⟨box, boxes⟩ := boxes
    obtain ⟨i, first⟩ := chunks e (.head _)
    obtain ⟨n, chunk⟩ := chunk
    rw [ranges_cons] at owned pairs far ⊢
    rw [Nat.mul_add, Nat.mul_one] at paid
    have away := owned.away (e.box, 24) (.head _)
    have away' := owned.away (e.data, e.size) (.tail _ (.head _))
    obtain ⟨inner, _, cross⟩ := List.pairwise_append.mp pairs
    have apart : Apart (e.box, 24) (e.data, e.size) :=
      (List.pairwise_cons.mp inner).1 _ (.head _)
    go_run
    go_give owned (chunkRanges cs) leads_putChunk pools gl code _ _
      (first.same (by region)) with q heap₁ done
    · exact fun t mem => far t (List.mem_append_left _ mem)
    · exact cross
    · exact fun t mem => far t (List.mem_append_left _ mem)
    · exact fun _ _ out => out
    · exact fun _ out _ => out
    have kept := bytes
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    rw [shift, BitVec.add_comm _ s.array]
    go_meet_keep owned 0x29cc60 [5 ↦ BitVec.ofNat 64 front.length, 6 ↦ c.box,
      7 ↦ s.array + BitVec.ofNat 64 (8 * j), 8 ↦ BitVec.ofNat 64 (front.length + 1),
      9 ↦ BitVec.ofNat 64 j, 10 ↦ a, 15 ↦ s.array + BitVec.ofNat 64 (8 * j)] with q₂ heap₂
    go_run 144
    have behind : Apart (s.array + BitVec.ofNat 64 (8 * j), 8)
        (s.array + BitVec.ofNat 64 (8 * j) + 8#64, 8 * cs.length) := split_apart _ (by omega)
    have part : Part (s.array + BitVec.ofNat 64 (8 * j) + 8#64, 8 * cs.length)
        (s.array, 8 * s.room) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      region
    have tail : BoxesAt (storeLE 8 heap₂ (s.array + BitVec.ofNat 64 (8 * j)) 0#64)
        (s.array + BitVec.ofNat 64 (8 * j) + 8#64) cs := boxes.same (by region)
    have keep' : Same (a, 72) heap
        (storeLE 8 heap₂ (s.array + BitVec.ofNat 64 (8 * j)) 0#64) := by region
    have next := owned.stores now.able
      (m' := storeLE 8 heap₂ (s.array + BitVec.ofNat 64 (8 * j)) 0#64) (by region)
    have same := owned.same (w := rewindRanges r a s) (by region)
      (m' := storeLE 8 heap₂ (s.array + BitVec.ofNat 64 (8 * j)) 0#64) (by region)
    refine ih (j + 1) _ _ _ _ _ _ jumps code (now.stores (by region)) next
      (List.pairwise_append.mp pairs).2.1 (fun t mem => far t (List.mem_append_right _ mem))
      (fun x mem => ?_) ⟨n, chunk.same (by region)⟩ ?_ (by omega) (by omega)
      (fun x hit => (keep' x hit).trans (keep x hit)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨i, chunk⟩ := chunks x (.tail _ mem)
      have at_ : (x.box, 24) ∈ chunkRanges cs := List.mem_flatMap.mpr ⟨x, mem, .head _⟩
      exact ⟨i, chunk.same fun y hit =>
        (same _ at_ y hit).trans ((bytes _ at_ y hit).trans (kept _ at_ y hit))⟩
    · rwa [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    all_goals try rw [BitVec.ofNat_add j 1]
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
