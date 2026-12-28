import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.RV64.Decode.ArenaAt
import BtcLean.Impl.ISA.RV64.Decode.ChunkAt
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The end of the function rewindSlow of btcd on x86-64

  The function has given all chunks but the last one away.

  Checked claims:

  * `leads_rewindEnd`: the script buffer has only the last chunk.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.RV64.Decode (ArenaAt Arena Chunk ChunkAt)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word} {a : Word}

set_option maxRecDepth 65536 in
/-- R10 has the address of the last chunk. The array of pointers is empty. -/
theorem leads_rewindEnd (rt : Runtime G) {s : Arena} {front : List Chunk} {c : Chunk} {i : Nat}
    {u : Nat → Word} {g : Flags} {m₀ m₁ heap : Memory} {ws rs l : List (Word × Nat)}
    {cost cost' k : Nat} (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m₀ rs l (G.deep + 88 + 120) cost')
    (now : Now G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551496#64) (G.deep + 88)
      [(r 4 + 18446744073709551496#64, 120), (r 4 + 8#64, 8), (a, 72), (s.array, 8 * s.room)]
      [(r 4 + 18446744073709551496#64, 120), (r 4 + 8#64, 8), (a, 72), (s.array, 8 * s.room),
        (r 4, 8), (c.box, 24), (c.data, c.size)] [] k heap)
    (mid : Midway G 112 r m u heap) (ret : readLE m (r 4) 8 = readLE m₀ (r 4) 8)
    (arena : ArenaAt G.base m₁ a s) (keep : Same (a, 72) m₁ heap) (all : s.chunks = front ++ [c])
    (chunk : ChunkAt G.base heap c i)
    (one : Apart (r 4 + 18446744073709551496#64, 120) (a, 72))
    (two : Apart (r 4 + 18446744073709551496#64, 120) (s.array, 8 * s.room))
    (three : Apart (a, 72) (s.array, 8 * s.room)) (four : Apart (a, 72) (c.box, 24))
    (five : Apart (s.array, 8 * s.room) (c.box, 24))
    (eight : Apart (r 4 + 18446744073709551496#64, 120) (c.box, 24))
    (six : Apart (a, 72) (r 4, 8)) (ten : Apart (s.array, 8 * s.room) (r 4, 8))
    (nine : Apart (r 4 + 18446744073709551496#64, 120) (r 4, 8))
    (u0 : u 0 = a) (u10 : u 10 = c.box) :
    Leads G.p G.lib ⟨btcdAMD64ArenaRewindBase + 269#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ArenaRewindBase, r, f, m, fs⟩ ws cost fun _ heap =>
        ArenaAt G.base heap a { s with chunks := [c] }) := by
  have barrier := rt.flag
  have self : Owned (reads G.p) (writes G.p) 8 (a, 72) := arena.self
  have slots : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := arena.slots
  have few := arena.few
  have fit := arena.fit
  have ptr := (keep.read (by region)).trans arena.ptr
  have cap := (keep.read (by region)).trans arena.cap
  have data := (keep.read (by region)).trans arena.data
  have off := (keep.read (by region)).trans arena.off
  have used := (keep.read (by region)).trans arena.used
  have alive := (keep.read (by region)).trans arena.alive
  have box : Owned (reads G.p) (writes G.p) 8 (c.box, 24) := chunk.box
  have ptr' := chunk.ptr
  have len' := chunk.len
  have cap' := chunk.cap
  rw [all, List.length_append, List.length_singleton] at fit
  have some : BitVec.ofNat 64 s.room ≠ 0#64 := by bv_omega
  xgo_resume 112
  xgo_run
  rw [ite_eq_right some]
  xgo_meet 0x754f45 [0 ↦ a, 2 ↦ BitVec.ofNat 64 s.room, 8 ↦ s.array, 10 ↦ c.box] with q heap₁
  have boxed : Same (c.box, 24) heap heap₁ := fun x hit =>
    spares (c.box, 24) (by simp) x hit (outside_iff.mpr fun t mem own => by
      obtain rfl := List.mem_singleton.mp mem
      exact eight x (Part.offsets (by decide) x own) hit)
  have data₁ : readLE heap₁ c.box 8 = c.data := (boxed.read (by region)).trans ptr'
  have stays : Same (r 4, 8) heap heap₁ := fun x hit =>
    spares (r 4, 8) (by simp) x hit (outside_iff.mpr fun t mem own => by
      obtain rfl := List.mem_singleton.mp mem
      exact nine x (Part.offsets (by decide) x own) hit)
  xgo_run
  xgo_meet 0x754f83 [0 ↦ a, 3 ↦ c.data] with q₂ heap₂
  xgo_run
  have item : Part (s.array, 8) (s.array, 8 * s.room) := by
    simpa using Part.at_ (s := (s.array, 8 * s.room)) 0#64 8 (by simp; omega)
  have home : readLE (storeLE 8 heap₁ s.array c.box) (r 4) 8 = readLE m₀ (r 4) 8 := by
    refine (Same.read (r := (r 4, 8)) (m := heap₁) (by region) .refl).trans ?_
    exact ((stays.read .refl).trans back).trans ret
  xgo_return
  obtain ⟨data', size'⟩ : s.data = c.data ∧ s.size = c.size := by
    rcases arena.last with ⟨none, _⟩ | ⟨b, last⟩
    · rw [all] at none
      exact absurd none (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · rw [all, List.getLast?_append, List.getLast?_singleton, Option.some_or] at last
      cases last
      exact ⟨rfl, rfl⟩
  refine ⟨arena.self, arena.slots, few, ?_, ?_, ?_, ?_, ?_,
    arena.bytes, ?_, ?_, ?_, ?_, ?_, ?_, .inr ⟨c.box, ?_⟩,
    ⟨List.pairwise_singleton _ _, fun d mem => arena.climbs.2 d ?_⟩, arena.inside, arena.low,
    arena.most⟩
  · exact Nat.le_trans (Nat.le_add_left 1 _) fit
  all_goals try dsimp only
  · x_fact
  · rw [List.length_singleton]
    x_fact
  · x_fact
  · intro j lt
    obtain rfl : j = 0 := by simpa using lt
    rw [Nat.mul_zero, BitVec.add_zero]
    change _ = c.box
    x_fact
  · rw [data']
    x_fact
  · rw [size']
    x_fact
  · rw [size']
    x_fact
  · x_fact
  · x_fact
  · x_fact
  · rw [data', size', List.getLast?_singleton]
  · rw [all, List.mem_singleton.mp mem]
    exact List.mem_append_right _ (.head _)

end BtcLean.Impl.ISA.X86.BtcdDecode
