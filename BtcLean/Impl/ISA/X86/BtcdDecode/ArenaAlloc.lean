import BtcLean.Impl.ISA.RV64.Decode.ArenaAlloc
import BtcLean.Impl.ISA.RV64.Decode.SliceWords
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.X86.BtcdDecode.Grow
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadGlobals

/-!
  # The function alloc of btcd on x86-64

  The function takes `n` bytes from a script buffer.

  Checked claims:

  * `leads_alloc`: the function returns `n` bytes if the transaction does not
    take more than 4 MiB in total. Otherwise it returns an error.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now Able Fresh count_le count_lt)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ArenaStep Chunk Grown climb chunkSize arenaLimit
  bytes_owned fresh_across take_mask)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word}

/-- The result of the function. The bytes are at RAX, and RDI has the error. -/
def Allocated (G : RV64.Go.Program) (m : Memory) (a : Word) (s : Arena) (n : Nat)
    (q : Nat → Word) (heap : Memory) : Prop :=
  if s.used + n ≤ arenaLimit then
    q 7 = 0#64 ∧ q 3 = BitVec.ofNat 64 n ∧ q 1 = BitVec.ofNat 64 n ∧
      ∃ t, ArenaStep G m heap a s t (q 0) n 0 ∧ Fresh G m heap [s.free] (q 0, n)
  else q 7 ≠ 0#64 ∧ ArenaAt G heap a s ∧ G.heap.room m ≤ G.heap.room heap

set_option maxRecDepth 65536 in
/-- RAX has the address of the script buffer and RBX has `n`. -/
theorem leads_alloc (rt : Runtime G) (msg : MessageLibrary G) (gl : ReadGlobals G S)
    (tables : DecodeTables G S) (pools : ScriptPools G pool) (pg : PoolGlobals G S pool)
    {s : Arena} {n : Nat} (code : Linked G.p BtcdDecodeAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 72), (s.array, 8 * s.room), s.free] []
      (G.deep + 104 + 32) (climb G.base s.size))
    (arena : ArenaAt G.base m (r 0) s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16)) (arg : r 3 = BitVec.ofNat 64 n)
    (few : n < 2 ^ 32) :
    Leads G.p G.lib ⟨btcdAMD64ArenaAllocBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ArenaAllocBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 72), (s.array, 8 * s.room), s.free] (climb G.base s.size)
          (Allocated G.base m (r 0) s n)) := by
  have own : Within S.I (0xf98c70#64, 16) := gl.full_own
  have shown : Shown (reads G.p) 8 (0xf98c70#64, 16) := gl.full_shown
  have full := gl.full
  have self : Owned (reads G.p) (writes G.p) 8 (r 0, 72) := arena.self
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
  xgo_start 24
  xgo_run
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  xgo_run
  have left : -(BitVec.ofNat 64 s.used + 18446744073705357312#64) =
      BitVec.ofNat 64 (4194304 - s.used) := by bv_omega
  have rest : BitVec.ofNat 64 s.size - BitVec.ofNat 64 s.off =
      BitVec.ofNat 64 (s.size - s.off) := by
    bv_omega
  rw [left]
  by_cases fits : s.used + n ≤ 4194304
  · rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
    xgo_run
    rw [rest]
    by_cases inner : s.size - s.off < n
    · rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr inner)]
      xgo_run
      have limit : n ≤ arenaLimit := by unfold arenaLimit; omega
      have larger : s.size < arenaLimit := by unfold arenaLimit; omega
      have prior := now
      replace now := prior
      xgo_call leads_grow rt msg tables pools pg (s := s) (n := n) with q heap
        ⟨c, i, d, cap, ⟨chunk, box, new, five⟩, enough, larger', place, one, two, grown, room⟩
      case arena => exact arena.same (by region) (by region)
      have data' := grown.data
      have space' := grown.space
      have used' := grown.used
      have big' : c.size ≤ arenaLimit := grown.size_le
      unfold arenaLimit at big'
      xgo_run
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      xgo_run
      xgo_return
      rw [ite_eq_left fits]
      have call := prior.stores (m' := storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
        (r 4 + 18446744073709551608#64) (r 5)) (r 4 + 8#64) (r 0)) (r 4 + 16#64)
        (BitVec.ofNat 64 n)) (r 4 + 18446744073709551584#64) 7687109#64) (by region)
      have paid := call.room
      dsimp only at paid
      have stores : Changes [(r 0, 72)] heap (storeLE 8 (storeLE 8 heap (r 0 + 48#64)
          (BitVec.ofNat 64 n)) (r 0 + 56#64) (BitVec.ofNat 64 s.used + BitVec.ofNat 64 n)) := by
        region
      have able : ∀ t ∈ [(r 0, 72)], Able G.base S t := fun t mem => by
        rw [List.mem_singleton.mp mem]
        exact now.able _ (by simp)
      have live (x : Word) (use : G.heap.live heap x) := by
        rw [← RV64.Go.live_same able stores] at use
        exact use
      have keep : G.heap.room (storeLE 8 (storeLE 8 heap (r 0 + 48#64) (BitVec.ofNat 64 n))
          (r 0 + 56#64) (BitVec.ofNat 64 s.used + BitVec.ofNat 64 n)) = G.heap.room heap :=
        RV64.Go.room_same able stores
      have taken := grown.take (n := n) (by region) (by dsimp only; omega) fits
      rw [Nat.zero_add, BitVec.ofNat_add s.used] at taken
      change G.heap.room _ + _ ≤ G.heap.room _ + _ at room paid
      refine ⟨trivial, trivial, trivial, _, ⟨taken, rfl, .inr ⟨c, i, ⟨chunk.same (by region),
        fresh_across box call.live fun x _ => live x,
        fresh_across new call.live fun x _ => live x, five⟩, rfl, rfl, rfl, rfl, rfl,
        fresh_across place call.live fun x _ => live x, one, two⟩, ?_,
          by change G.heap.room _ + _ ≤ G.heap.room _ + _ + _; dsimp only; omega⟩,
        Fresh.more (Fresh.part (fresh_across new call.live fun x _ => live x) ?_)
          (List.nil_subset _)⟩
      · simpa using bytes_owned chunk.data 0 n (by omega)
      · region
    · rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr inner)]
      xgo_run
      rw [← BitVec.ofNat_add, ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      xgo_run
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      xgo_run
      xgo_return
      rw [ite_eq_left fits]
      have place : n ≠ 0 → s.data + (BitVec.ofNat 64 s.off &&&
          (-BitVec.ofNat 64 n).sshiftRight 63) = s.data + BitVec.ofNat 64 s.off := fun some => by
        rw [show -BitVec.ofNat 64 n = 0#64 - BitVec.ofNat 64 n from (BitVec.zero_sub _).symm,
          take_mask some (by omega)]
      generalize s.data + (BitVec.ofNat 64 s.off &&& (-BitVec.ofNat 64 n).sshiftRight 63) = p
        at place ⊢
      have stores : Changes [(r 4 + 18446744073709551608#64, 8), (r 0, 72)] m
          (storeLE 8 (storeLE 8 (storeLE 8 m (r 4 + 18446744073709551608#64) (r 5))
            (r 0 + 48#64) (BitVec.ofNat 64 (n + s.off))) (r 0 + 56#64)
            (BitVec.ofNat 64 s.used + BitVec.ofNat 64 n)) := by
        region
      have able : ∀ t ∈ [(r 4 + 18446744073709551608#64, 8), (r 0, 72)], Able G.base S t :=
        List.forall_mem_cons.mpr ⟨(now.able _ (.head _)).part (by region),
          List.forall_mem_singleton.mpr (now.able _ (.tail _ (.tail _ (.head _))))⟩
      have free := now.held (s.data + BitVec.ofNat 64 s.off, s.size - s.off) (by simp)
      have free' := now.able (s.data + BitVec.ofNat 64 s.off, s.size - s.off) (by simp)
      have live (x : Word) (use : G.heap.live m x) := by
        rw [← RV64.Go.live_same able stores] at use
        exact use
      have keep : G.heap.room (storeLE 8 (storeLE 8 (storeLE 8 m
          (r 4 + 18446744073709551608#64) (r 5)) (r 0 + 48#64) (BitVec.ofNat 64 (n + s.off)))
          (r 0 + 56#64) (BitVec.ofNat 64 s.used + BitVec.ofNat 64 n)) = G.heap.room m :=
        RV64.Go.room_same able stores
      have taken := (arena.same (heap := storeLE 8 m (r 4 + 18446744073709551608#64) (r 5))
        (by region) (by region)).take (n := n) (by region) (by omega) fits
      rw [BitVec.ofNat_add s.used, Nat.add_comm s.off] at taken
      refine ⟨trivial, trivial, trivial, _, ⟨taken, rfl, .inl ⟨by rw [Nat.add_comm], place⟩, ?_,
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
    xgo_run
    xgo_return
    rw [ite_eq_right fits]
    refine ⟨by decide, arena.same (by region) (by region), ?_⟩
    exact (RV64.Go.room_same (w := [(r 4 + 18446744073709551608#64, 8)]) (fun t mem => by
      rw [List.mem_singleton.mp mem]
      exact (now.able _ (.head _)).part (by region))
      (m := m) (m' := storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) (by region)).ge

end BtcLean.Impl.ISA.X86.BtcdDecode
