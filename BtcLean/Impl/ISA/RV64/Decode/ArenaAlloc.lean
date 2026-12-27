import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.RV64.Decode.ArenaStep
import BtcLean.Impl.ISA.RV64.Decode.Grow
import BtcLean.Impl.ISA.RV64.Decode.ReadGlobals
import BtcLean.Impl.ISA.RV64.Decode.SliceWords

/-!
  # The function alloc of btcd on RV64

  The function takes `n` bytes from a script buffer.

  Checked claims:

  * `leads_alloc`: the function returns `n` bytes if the transaction does not
    take more than 4 MiB in total. Otherwise it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

/-- The result of the function. The bytes are at X10, and X13 has the error. -/
def Allocated (G : Program) (m : Memory) (a : Word) (s : Arena) (n : Nat) (q : Nat → Word)
    (heap : Memory) : Prop :=
  if s.used + n ≤ arenaLimit then
    q 13 = 0#64 ∧ q 11 = BitVec.ofNat 64 n ∧ q 12 = BitVec.ofNat 64 n ∧
      ∃ t, ArenaStep G m heap a s t (q 10) n 0 ∧ Fresh G m heap [s.free] (q 10, n)
  else q 13 ≠ 0#64 ∧ ArenaAt G heap a s ∧ G.heap.room m ≤ G.heap.room heap

/-- The function keeps the offset only if it takes some bytes. -/
theorem take_mask {off : Word} {n : Nat} (some : n ≠ 0) (few : n < 2 ^ 63) :
    off &&& BitVec.sshiftRight (0#64 - BitVec.ofNat 64 n) 63 = off := by
  have neg : 9223372036854775808#64 ≤ 0#64 - BitVec.ofNat 64 n := by bv_omega
  generalize 0#64 - BitVec.ofNat 64 n = x at neg
  bv_decide

set_option maxRecDepth 65536 in
/-- X10 has the address of the script buffer and X11 has `n`. -/
theorem leads_alloc (rt : Runtime G) (msg : MessageLibrary G) (gl : ReadGlobals G S)
    (tables : DecodeTables G S) (pools : ScriptPools G pool) (pg : PoolGlobals G S pool)
    {s : Arena} {n : Nat} (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room), s.free] []
      (G.deep + 104 + 24) (climb G s.size))
    (arena : ArenaAt G m (r 10) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (arg : r 11 = BitVec.ofNat 64 n)
    (few : n < 2 ^ 32) :
    Leads G.p G.lib ⟨btcdRV64ArenaAllocBase, r, m⟩
      (Returned G ⟨btcdRV64ArenaAllocBase, r, m⟩
        [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room), s.free] (climb G s.size)
          (Allocated G m (r 10) s n)) := by
  have own := gl.full_own
  have shown := gl.full_shown
  have full := gl.full
  have self := arena.self
  have data := arena.data
  have len := arena.len
  have space := arena.space
  have off := arena.off
  have used := arena.used
  have inside := arena.inside
  have low := arena.low
  have most := arena.most
  unfold Allocated Arena.free
  unfold Arena.free at ready
  have big := arena.size_le
  unfold arenaLimit at most big ⊢
  go_start 24
  go_run
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  go_run
  have left : 0#64 - (BitVec.ofNat 64 s.used + 18446744073705357312#64) =
      BitVec.ofNat 64 (4194304 - s.used) := by bv_omega
  have rest : BitVec.ofNat 64 s.size - BitVec.ofNat 64 s.off =
      BitVec.ofNat 64 (s.size - s.off) := by
    bv_omega
  rw [left]
  by_cases fits : s.used + n ≤ 4194304
  · rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
    go_run
    rw [rest]
    by_cases inner : s.size - s.off < n
    · rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr inner)]
      go_run
      have before : ArenaAt G (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
          (r 2 + 18446744073709551592#64) (r 1)) (r 2 + 18446744073709551592#64) (r 1))
          (r 2 + 8#64) (r 10)) (r 2 + 16#64) (BitVec.ofNat 64 n)) (r 10) s :=
        arena.same (by region) (by region)
      have limit : n ≤ arenaLimit := by unfold arenaLimit; omega
      have larger : s.size < arenaLimit := by unfold arenaLimit; omega
      have prior := now.stores (m' := storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
        (r 2 + 18446744073709551592#64) (r 1)) (r 2 + 18446744073709551592#64) (r 1))
        (r 2 + 8#64) (r 10)) (r 2 + 16#64) (BitVec.ofNat 64 n)) (by region)
      replace now := now
      go_call leads_grow rt msg tables pools pg (s := s) (n := n) with q heap
        ⟨c, i, d, cap, ⟨chunk, box, new, five⟩, enough, larger', place, one, two, grown, room⟩
      have data' := grown.data
      have space' := grown.space
      have used' := grown.used
      have big' : c.size ≤ arenaLimit := grown.size_le
      unfold arenaLimit at big'
      go_run
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      go_run
      go_return
      rw [ite_eq_left fits]
      have paid := prior.room
      dsimp only at paid
      have stores : Changes [(r 10, 72)] heap (storeLE 8 (storeLE 8 heap (r 10 + 48#64)
        (BitVec.ofNat 64 n)) (r 10 + 56#64) (BitVec.ofNat 64 s.used + BitVec.ofNat 64 n)) := by
        region
      have able : ∀ t ∈ [(r 10, 72)], Able G S t := fun t mem => by
        rw [List.mem_singleton.mp mem]
        exact now.able _ (by simp)
      have live (x : Word) (use : G.heap.live heap x) := by
        rw [← live_same able stores] at use
        exact use
      have keep := room_same able stores
      have taken := grown.take (n := n) (by region) (by dsimp only; omega) fits
      rw [Nat.zero_add, BitVec.ofNat_add s.used] at taken
      refine ⟨trivial, trivial, trivial, _, ⟨taken, rfl, .inr ⟨c, i, ⟨chunk.same (by region),
        fresh_across box prior.live fun x _ => live x,
        fresh_across new prior.live fun x _ => live x, five⟩, rfl, rfl, rfl, rfl, rfl,
        fresh_across place prior.live fun x _ => live x, one, two⟩, ?_, by dsimp only; omega⟩,
        Fresh.more (Fresh.part (fresh_across new prior.live fun x _ => live x) ?_)
          (List.nil_subset _)⟩
      · simpa using bytes_owned chunk.data 0 n (by omega)
      · region
    · rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr inner)]
      go_run
      rw [← BitVec.ofNat_add, ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      go_run
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      go_run
      go_return
      rw [ite_eq_left fits]
      have place : n ≠ 0 → s.data + (BitVec.ofNat 64 s.off &&&
          BitVec.sshiftRight (0#64 - BitVec.ofNat 64 n) 63) = s.data + BitVec.ofNat 64 s.off :=
        fun some => by rw [take_mask some (by omega)]
      generalize s.data + (BitVec.ofNat 64 s.off &&&
        BitVec.sshiftRight (0#64 - BitVec.ofNat 64 n) 63) = p at place ⊢
      have stores : Changes [(r 2 + 18446744073709551592#64, 24), (r 10, 72)] m
          (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
        (r 2 + 18446744073709551592#64) (r 1)) (r 2 + 18446744073709551592#64) (r 1))
        (r 10 + 48#64) (BitVec.ofNat 64 (s.off + n))) (r 10 + 56#64)
        (BitVec.ofNat 64 s.used + BitVec.ofNat 64 n)) := by
        region
      have able : ∀ t ∈ [(r 2 + 18446744073709551592#64, 24), (r 10, 72)], Able G S t :=
        List.forall_mem_cons.mpr ⟨now.able _ (.head _),
          List.forall_mem_singleton.mpr (now.able _ (.tail _ (.tail _ (.head _))))⟩
      have free := now.held (s.data + BitVec.ofNat 64 s.off, s.size - s.off) (by simp)
      have free' := now.able (s.data + BitVec.ofNat 64 s.off, s.size - s.off) (by simp)
      have live (x : Word) (use : G.heap.live m x) := by
        rw [← live_same able stores] at use
        exact use
      have keep := room_same able stores
      have taken := (arena.same (heap := storeLE 8 (storeLE 8 m
        (r 2 + 18446744073709551592#64) (r 1)) (r 2 + 18446744073709551592#64) (r 1))
        (by region) (by region)).take (n := n) (by region) (by omega) fits
      rw [BitVec.ofNat_add s.used] at taken
      refine ⟨trivial, trivial, trivial, _, ⟨taken, rfl, .inl ⟨rfl, place⟩, ?_,
        by dsimp only; omega⟩, fun x hit => ?_⟩
      · by_cases some : n = 0
        · subst some
          exact ⟨⟨Nat.mod_one _, by simpa using p.isLt.le,
            fun _ no => (Nat.not_lt_zero _ no).elim⟩, by simpa using p.isLt.le,
            fun _ no => (Nat.not_lt_zero _ no).elim⟩
        · rw [place some]
          exact bytes_owned arena.bytes s.off n (by omega)
      · have some : n ≠ 0 := by
          rintro rfl
          exact Nat.not_lt_zero _ hit
        rw [place some] at hit
        have part : Hits (s.data + BitVec.ofNat 64 s.off, s.size - s.off) x :=
          Nat.lt_of_lt_of_le hit (by dsimp only; omega)
        exact ⟨(free' x part).1, (free' x part).2.1, live x (free x part).live,
          fun _ => ⟨_, .head _, part⟩⟩
  · rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    go_return
    rw [ite_eq_right fits]
    refine ⟨by decide, arena.same (by region) (by region), ?_⟩
    exact (room_same (w := [(r 2 + 18446744073709551592#64, 24)]) (fun t mem => by
      rw [List.mem_singleton.mp mem]
      exact now.able _ (by simp)) (by region)).ge

end BtcLean.Impl.ISA.RV64.Decode
