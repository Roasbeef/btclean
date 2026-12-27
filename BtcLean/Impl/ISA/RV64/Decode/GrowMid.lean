import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.RV64.Decode.DecodeTables
import BtcLean.Impl.ISA.RV64.Decode.GrowEnd

/-!
  # The array of pointers in the function grow of btcd on RV64

  The function has a new chunk. If the array of pointers is full, it moves the
  pointers to a larger one.

  Checked claims:

  * `leads_growMid`: the script buffer has one more chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- X5 has the address of the new chunk. -/
theorem leads_growMid (rt : Runtime G) (msg : MessageLibrary G) (tables : DecodeTables G S)
    {s : Arena} {n i k : Nat} {c : Chunk}
    {u : Nat → Word} {heap : Memory} (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G s.size))
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)],
        climb G s.size, m⟩ (r 2 + 18446744073709551512#64) G.deep
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72),
        (s.array, 8 * s.room), (c.box, 24), (c.data, c.size)]
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72),
        (s.array, 8 * s.room), (c.box, 24), (c.data, c.size)]
      [(c.box, 24), (c.data, c.size)] k heap)
    (budget : climb G c.size + (G.fee + 160) ≤ k) (arena : ArenaAt G heap (r 10) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (chunk : ChunkAt G heap c i)
    (enough : n ≤ c.size) (larger : s.size < c.size)
    (one : Apart (r 10, 72) (c.box, 24))
    (three : Apart (s.array, 8 * s.room) (c.box, 24))
    (four : Apart (s.array, 8 * s.room) (c.data, c.size))
    (five : Apart (c.box, 24) (c.data, c.size))
    (six : Apart (r 2 + 18446744073709551512#64, 104) (c.box, 24))
    (u2 : u 2 = r 2 + 18446744073709551512#64) (u27 : u 27 = G.thread) (u5 : u 5 = c.box)
    (arg : readLE heap (r 2 + 8#64) 8 = r 10)
    (back : readLE heap (r 2 + 18446744073709551512#64) 8 = r 1) :
    Leads G.p G.lib ⟨btcdRV64ArenaGrowBase + 150#64, u, heap⟩
      (Returned G ⟨btcdRV64ArenaGrowBase, r, m⟩
        [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] (climb G s.size) fun _ heap =>
          Grown G m (r 10) s n heap) := by
  have self := arena.self
  have slots := arena.slots
  have barrier := rt.flag
  have few := climbs_few arena.climbs
  have fit := arena.fit
  have small := arena.few
  have ptr := arena.ptr
  have count := arena.count
  have cap := arena.cap
  have used := arena.used
  have alive := arena.alive
  have type : Within S.I (0x496a20#64, 48) := tables.bytesPointer.own
  have size : readLE S.start 0x496a20#64 8 = 8#64 := tables.bytesPointer.read 0 8 8 (by decide)
  have front : Shown G.p.readable 8 (s.array, 8 * s.chunks.length) :=
    ⟨slots.aligned, by simpa using slots.read.field 0 (8 * s.chunks.length) (by dsimp only; omega)⟩
  have boxes : Slots heap s.array s.chunks.length fun j => (s.chunks[j]?.map Chunk.box).getD 0#64 :=
    fun j lt => by simpa [lt] using arena.items j lt
  go_rest 104
  go_run
  rw [← BitVec.ofNat_add]
  by_cases full : s.chunks.length < s.room
  · rw [ite_eq_left (by simp only [BitVec.toNat_ofNat]; omega)]
    refine leads_growEnd rt jumps code ready now (by omega) arena chunk enough larger
      (fun x hit => ?_) slots small full (by region) one three four five (by region) arena.items
      ptr cap arena.used arena.alive ?_ ?_ ?_ ?_ ?_ ?_ back <;> try rv_fact
    have mem : (s.array, 8 * s.room) ∈ [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16),
      (r 10, 72), (s.array, 8 * s.room), (c.box, 24), (c.data, c.size)] := by simp
    exact ⟨(now.able _ mem x hit).1, (now.able _ mem x hit).2.1, (now.held _ mem x hit).live,
      fun _ => ⟨_, .head _, hit⟩⟩
  · rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    go_call msg.growSlice _ _ _ 8 s.chunks.length 1 s.room 8 with q heap₁
      ⟨cap', more, most, q11, q12, new, slots', copied⟩
    have boxes₁ := (boxes.same (heap := storeLE 8 heap (r 2 + 18446744073709551592#64) c.box)
      (by region)).copy copied
    have chunk₁ : ChunkAt G heap₁ c i := chunk.same (by region)
    go_run
    go_meet 0x29cb4e [5 ↦ r 10, 10, 11] with q₂ heap₂
    have boxes₂ := boxes₁.same (heap := storeLE 8 heap₂ (r 10) (q 10)) (by region)
    have chunk₂ : ChunkAt G heap₂ c i := chunk₁.same (by region)
    go_run 230
    have same : s.room = s.chunks.length := by omega
    refine leads_growEnd rt jumps code ready (d := q 10) (cap := cap')
      (k := k - (G.fee + 160)) ?_ (by omega) arena
      (chunk₂.same (by region))
      enough larger ?_ slots' (by omega) (by omega) (by region) one (by region) (by region) five
      (by region) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · go_state
    · have after := now.stores (m' := storeLE 8 heap₂ (r 10) (q 10)) (by region)
      intro x hit
      obtain ⟨one, two, three, four⟩ := after.made _ (.head _) x hit
      exact ⟨one, two, three, fun use => by obtain ⟨_, mem, _⟩ := four use; cases mem⟩
    · intro j lt
      simpa [lt] using boxes₂ j lt
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
