import BtcLean.Impl.ISA.RV64.Decode.ArenaRewind
import BtcLean.Impl.ISA.RV64.Decode.ChunkList
import BtcLean.Impl.ISA.X86.BtcdDecode.PutChunk
import BtcLean.Impl.ISA.X86.BtcdDecode.RewindEnd
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # The loop over the chunks in the function rewindSlow of btcd on x86-64

  Checked claims:

  * `leads_rewindLoop`: the function gives all chunks but the last one away.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Able Given Off Now Pool count_le)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt BoxesAt Chunk ChunkAt arena_item boxes_at
  chunkRanges ranges_cons split_apart)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word} {a : Word}

set_option maxRecDepth 65536 in
/-- The function has given `j` chunks away. The chunks `cs` and the last chunk
are left. -/
theorem leads_rewindLoop (rt : Runtime G) (pools : ScriptPools G pool)
    (gl : PoolGlobals G S pool) {rs l : List (Word × Nat)} {cost' : Nat} {m₀ m₁ : Memory}
    (ready : Ready G S r m₀ rs l (G.deep + 88 + 120) cost') {s : Arena} {front : List Chunk}
    {c : Chunk} (arena : ArenaAt G.base m₁ a s) (all : s.chunks = front ++ [c])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (one : Apart (r 4 + 18446744073709551496#64, 120) (a, 72))
    (two : Apart (r 4 + 18446744073709551496#64, 120) (s.array, 8 * s.room))
    (three : Apart (a, 72) (s.array, 8 * s.room)) (four : Apart (a, 72) (c.box, 24))
    (five : Apart (s.array, 8 * s.room) (c.box, 24))
    (eight : Apart (r 4 + 18446744073709551496#64, 120) (c.box, 24))
    (seven : Apart (r 4 + 8#64, 8) (s.array, 8 * s.room))
    (six : Apart (a, 72) (r 4, 8)) (ten : Apart (s.array, 8 * s.room) (r 4, 8))
    (nine : Apart (r 4 + 18446744073709551496#64, 120) (r 4, 8))
    (cs : List Chunk) :
    ∀ (j : Nat) (u : Nat → Word) (g : Flags) (m heap : Memory) (ws : List (Word × Nat))
      (cost k : Nat),
      Linked G.p BtcdDecodeAMD64.image heap →
      Now G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551496#64) (G.deep + 88)
        [(r 4 + 18446744073709551496#64, 120), (r 4 + 8#64, 8), (a, 72), (s.array, 8 * s.room)]
        [(r 4 + 18446744073709551496#64, 120), (r 4 + 8#64, 8), (a, 72), (s.array, 8 * s.room),
          (r 4, 8), (c.box, 24), (c.data, c.size)] [] k heap →
      Pool G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551496#64)
        [(r 4 + 18446744073709551496#64, 120), (r 4 + 8#64, 8), (a, 72), (s.array, 8 * s.room),
          (r 4, 8), (c.box, 24), (c.data, c.size)] (chunkRanges cs) heap →
      (chunkRanges cs).Pairwise Apart → (∀ t ∈ chunkRanges cs, Off G.base t) →
      (∀ x ∈ cs, ∃ i, ChunkAt G.base heap x i) → (∃ i, ChunkAt G.base heap c i) →
      BoxesAt heap (s.array + BitVec.ofNat 64 (8 * j)) cs → j + cs.length = front.length →
      2 * G.fee * cs.length ≤ k → Same (a, 72) m₁ heap →
      readLE heap (r 4 + 18446744073709551600#64) 8 = s.array →
      readLE heap (r 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 (front.length + 1) →
      readLE heap (r 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 front.length →
      readLE heap (r 4 + 18446744073709551592#64) 8 = c.box →
      readLE heap (r 4 + 8#64) 8 = a → Midway G 112 r m u heap →
      readLE m (r 4) 8 = readLE m₀ (r 4) 8 →
      u 0 = a → u 1 = BitVec.ofNat 64 j → u 2 = BitVec.ofNat 64 front.length →
      u 8 = BitVec.ofNat 64 (front.length + 1) → u 9 = s.array → u 10 = c.box →
      Leads G.p G.lib ⟨btcdAMD64ArenaRewindBase + 160#64, u, g, heap, fs⟩
        (Gave G ⟨btcdAMD64ArenaRewindBase, r, f, m, fs⟩ ws (chunkRanges cs) cost fun _ heap =>
          ArenaAt G.base heap a { s with chunks := [c] }) := by
  have barrier := rt.flag
  have self : Owned (reads G.p) (writes G.p) 8 (a, 72) := arena.self
  have slots : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := arena.slots
  have few := arena.few
  have fit := arena.fit
  rw [all, List.length_append, List.length_singleton] at fit
  have shift (j : Nat) : BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (8 * j) := by
    rw [Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
  induction cs with
  | nil =>
    intro j u g m heap ws cost k code now owned _ _ _ chunk _ eq paid keep array size best place
      arg mid ret u0 u1 u2 u8 u9 u10
    rw [List.length_nil, Nat.add_zero] at eq
    subst eq
    obtain ⟨i, chunk⟩ := chunk
    have ptr := (keep.read (by region)).trans arena.ptr
    have count := (keep.read (by region)).trans arena.count
    rw [all, List.length_append, List.length_singleton] at count
    have box : Owned (reads G.p) (writes G.p) 8 (c.box, 24) := chunk.box
    xgo_resume 112
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    xgo_meet 0x754e71 [0 ↦ a, 1 ↦ BitVec.ofNat 64 front.length,
      2 ↦ BitVec.ofNat 64 front.length, 8 ↦ BitVec.ofNat 64 (front.length + 1), 9 ↦ s.array,
      10 ↦ c.box, 11 ↦ s.array] with q heap₁
    xgo_run 160
    xgo_run
    rw [← BitVec.ofNat_add, ite_eq_left ((count_le (by omega) (by omega)).mpr le_rfl)]
    have boxed : Same (c.box, 24) heap heap₁ := fun x hit =>
      spares (c.box, 24) (by simp) x hit (outside_iff.mpr fun t mem own => by
        obtain rfl := List.mem_singleton.mp mem
        exact eight x (Part.offsets (by decide) x own) hit)
    have part : Part (s.array + BitVec.ofNat 64 (8 * front.length), 8)
        (s.array, 8 * s.room) := by
      have item := (arena_item (G := G.base) arena front.length (by
        rw [all, List.length_append, List.length_singleton]; omega)).1
      rwa [shift, BitVec.add_comm] at item
    rw [shift] at code ⊢
    have same : Same (a, 72) heap (storeLE 8 heap₁
        (s.array + BitVec.ofNat 64 (8 * front.length)) 0#64) := by region
    refine Leads.mono (leads_rewindEnd rt code ready (now.stores ?_) ?_ ret arena ?_ all
      (chunk.same ?_) one two three four five eight six ten nine ?_ ?_) fun _ h => Returned.gave h _
    · region
    · xgo_midway
    · exact fun x hit => (same x hit).trans (keep x hit)
    · exact fun x hit => ((show Same (c.box, 24) heap₁ (storeLE 8 heap₁
        (s.array + BitVec.ofNat 64 (8 * front.length)) 0#64) by region) x hit).trans (boxed x hit)
    all_goals x_fact
  | cons e cs ih =>
    intro j u g m heap ws cost k code now owned pairs far chunks chunk boxes eq paid keep array
      size best place arg mid ret u0 u1 u2 u8 u9 u10
    rw [List.length_cons] at eq paid
    have ptr := (keep.read (by region)).trans arena.ptr
    have count := (keep.read (by region)).trans arena.count
    rw [all, List.length_append, List.length_singleton] at count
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
    have at_ : readLE heap (s.array + BitVec.ofNat 64 j <<< 3) 8 = e.box := by
      rw [shift]
      exact box
    xgo_resume 112
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    rw [ite_eq_right (by
      intro eq'
      have := congrArg BitVec.toNat eq'
      simp only [BitVec.toNat_ofNat] at this
      omega)]
    xgo_run
    xgo_give owned (chunkRanges cs) leads_putChunk (i := i) pools gl
      with q heap₁ done
    · exact first.same (by region)
    · exact fun t mem => far t (List.mem_append_left _ mem)
    · exact cross
    · exact fun t mem => far t (List.mem_append_left _ mem)
    · exact fun _ _ out => out
    · exact fun _ out _ => out
    have kept := bytes
    xgo_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    xgo_meet_keep owned 0x754e71 [0 ↦ a, 1 ↦ BitVec.ofNat 64 j,
      2 ↦ BitVec.ofNat 64 front.length, 8 ↦ BitVec.ofNat 64 (front.length + 1), 9 ↦ s.array,
      10 ↦ c.box, 11 ↦ s.array] with q₂ heap₂
    xgo_run 160
    rw [shift] at code ⊢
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
    have same := owned.same (fun q mem => ⟨q, mem, .refl⟩)
      (m' := storeLE 8 heap₂ (s.array + BitVec.ofNat 64 (8 * j)) 0#64) (by region)
    refine ih (j + 1) _ _ heap₁ _ _ _ _ code (now.stores (by region)) next
      (List.pairwise_append.mp pairs).2.1 (fun t mem => far t (List.mem_append_right _ mem))
      (fun x mem => ?_) ⟨n, chunk.same (by region)⟩ ?_ (by omega) (by omega)
      (fun x hit => (keep' x hit).trans (keep x hit)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨i, chunk⟩ := chunks x (.tail _ mem)
      have at_ : (x.box, 24) ∈ chunkRanges cs := List.mem_flatMap.mpr ⟨x, mem, .head _⟩
      exact ⟨i, chunk.same fun y hit =>
        (same _ at_ y hit).trans ((bytes _ at_ y hit).trans (kept _ at_ y hit))⟩
    · rwa [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    all_goals try rw [BitVec.ofNat_add j 1]
    case refine_8 => xgo_midway
    all_goals x_fact

end BtcLean.Impl.ISA.X86.BtcdDecode
