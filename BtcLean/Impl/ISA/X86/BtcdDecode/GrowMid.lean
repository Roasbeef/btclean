import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.X86.BtcdDecode.DecodeTables
import BtcLean.Impl.ISA.X86.BtcdDecode.GrowEnd
import BtcLean.Impl.ISA.X86.Chain.Go.MessageLibrary

/-!
  # The array of pointers in the function grow of btcd on x86-64

  The function has a new chunk. If the array of pointers is full, it moves the
  pointers to a larger one.

  Checked claims:

  * `leads_growMid`: the script buffer has one more chunk.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now Slots)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt Chunk ChunkAt Grown climb climbs_few)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word} {a : Word}

set_option maxRecDepth 65536 in
/-- RDX has the address of the new chunk. -/
theorem leads_growMid (rt : Runtime G) (msg : MessageLibrary G) (tables : DecodeTables G S)
    {s : Arena} {n i k : Nat} {c : Chunk} {u : Nat → Word} {g : Flags} {heap : Memory}
    (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G.base s.size))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)],
        climb G.base s.size, m⟩ (r 4 + 18446744073709551512#64) G.deep
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room),
        (c.box, 24), (c.data, c.size)]
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room),
        (r 4, 8), (c.box, 24), (c.data, c.size)] [(c.box, 24), (c.data, c.size)] k heap)
    (mid : Midway G 96 r m u heap)
    (budget : climb G.base c.size + (G.fee + 160) ≤ k) (arena : ArenaAt G.base heap a s)
    (chunk : ChunkAt G.base heap c i) (enough : n ≤ c.size) (larger : s.size < c.size)
    (one : Apart (a, 72) (c.box, 24))
    (three : Apart (s.array, 8 * s.room) (c.box, 24))
    (four : Apart (s.array, 8 * s.room) (c.data, c.size))
    (five : Apart (c.box, 24) (c.data, c.size))
    (six : Apart (r 4 + 18446744073709551512#64, 104) (c.box, 24))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (u2 : u 2 = c.box) (arg : readLE heap (r 4 + 8#64) 8 = a) :
    Leads G.p G.lib ⟨btcdAMD64ArenaGrowBase + 158#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ArenaGrowBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] (climb G.base s.size) fun _ heap =>
          Grown G.base m a s n heap) := by
  have self : Owned (reads G.p) (writes G.p) 8 (a, 72) := arena.self
  have slots : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := arena.slots
  have barrier := rt.flag
  have few := climbs_few arena.climbs
  have fit := arena.fit
  have small := arena.few
  have ptr := arena.ptr
  have count := arena.count
  have cap := arena.cap
  have used := arena.used
  have alive := arena.alive
  have type : Within S.I (0x9bdce0#64, 48) := tables.bytesPointer.own
  have width : readLE S.start 0x9bdce0#64 8 = 8#64 := tables.bytesPointer.read 0 8 8 (by decide)
  have front : Shown (reads G.p) 8 (s.array, 8 * s.chunks.length) :=
    ⟨slots.aligned, by simpa using slots.read.field 0 (8 * s.chunks.length) (by dsimp only; omega)⟩
  have boxes : Slots heap s.array s.chunks.length fun j => (s.chunks[j]?.map Chunk.box).getD 0#64 :=
    fun j lt => by simpa [lt] using arena.items j lt
  have home : Apart (s.array, 8 * s.room) (r 4, 8) := fun x hit other =>
    ready.clear (s.array, 8 * s.room) (.tail _ (.tail _ (.head _))) x other hit
  xgo_resume 96
  xgo_run
  rw [← BitVec.ofNat_add]
  by_cases full : s.chunks.length < s.room
  · rw [ite_eq_left (by simp only [BitVec.toNat_ofNat]; omega)]
    refine leads_growEnd rt code ready now ?_ (by omega) arena chunk enough larger
      (fun x hit => ?_) slots small full (by region) one three four five (by region) home
      arena.items ptr cap arena.used arena.alive ?_ ?_ ?_ ?_
    · xgo_midway
    · have mem : (s.array, 8 * s.room) ∈ [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16),
        (a, 72), (s.array, 8 * s.room), (r 4, 8), (c.box, 24), (c.data, c.size)] := by simp
      have able : (s.array, 8 * s.room) ∈ [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16),
        (a, 72), (s.array, 8 * s.room), (c.box, 24), (c.data, c.size)] := by simp
      exact ⟨(now.able _ able x hit).1, (now.able _ able x hit).2.1, (now.held _ mem x hit).live,
        fun _ => ⟨_, .head _, hit⟩⟩
    all_goals x_fact
  · rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    xgo_call msg.growSlice S _ _ _ _ 8 s.chunks.length 1 s.room 8 with q heap₁
      ⟨cap', more, most, q3, q1, new, slots', copied⟩
    have boxes₁ := (boxes.same (heap := storeLE 8 (storeLE 8 heap
        (r 4 + 18446744073709551584#64) c.box) (r 4 + 18446744073709551512#64) 7687436#64)
      (by region)).copy copied
    have chunk₁ : ChunkAt G.base heap₁ c i := chunk.same (by region)
    xgo_run
    xgo_meet 0x754d2d [0 ↦ q 0, 2 ↦ a, 3 ↦ BitVec.ofNat 64 (s.chunks.length + 1)] with q₂ heap₂
    have boxes₂ := boxes₁.same (heap := storeLE 8 heap₂ a (q 0)) (by region)
    have chunk₂ : ChunkAt G.base heap₂ c i := chunk₁.same (by region)
    xgo_run 248
    have same : s.room = s.chunks.length := by omega
    have apart := Ready.other ready now (n := 104) (by omega) (s := (q 0, 8 * cap'))
      (.head _)
    have after := now.stores (m' := storeLE 8 heap₂ a (q 0)) (by region)
    have home' : Apart (q 0, 8 * cap') (r 4, 8) := fun x hit other =>
      apart (r 4, 8) (by simp) x hit other
    refine leads_growEnd rt code ready (d := q 0) (cap := cap')
      (k := k - (G.fee + 160))
      (after.less (by region) (by region) (by region) le_rfl (by omega)) ?_ (by omega) arena
      (chunk₂.same (by region)) enough larger ?_ ?_ (by omega) (by omega) (by region) one
      (by region) (by region) five (by region) home' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · xgo_midway
    · intro x hit
      obtain ⟨one, two, three, four⟩ := after.made _ (.head _) x hit
      exact ⟨one, two, three, fun use => by
        obtain ⟨_, mem, _⟩ := four use
        cases mem⟩
    · exact slots'
    · intro j lt
      simpa [lt] using boxes₂ j lt
    all_goals x_fact

end BtcLean.Impl.ISA.X86.BtcdDecode
