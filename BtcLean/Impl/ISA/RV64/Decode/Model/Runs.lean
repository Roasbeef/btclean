import BtcLean.Impl.ISA.RV64.Chain.Model.Start
import BtcLean.Impl.ISA.RV64.Decode.BlockDecode
import BtcLean.Impl.ISA.RV64.Decode.Model.Images

/-!
  # btcd's block reader runs in the simple program

  Checked claims:

  * `runs_blockDecode`: for each input of at most 200 bytes there are a program and a memory that
    meet all assumptions of `leads_blockDecode` at once. So the theorem says something.
  * `runs_block`: if the input is a block whose transactions have inputs, the reader returns it.
  * `exists_block`: there is such a block of 141 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.Symbolic
open Go Wide Chain.Model BlockRules
open BtcLean.Serialize (Codec)

/-- The address of the block. -/
abbrev blockAt : Word := 0x0f100000#64

/-- The address of the reader. -/
abbrev readerAt : Word := 0x0f200000#64

/-- The registers at the start. -/
def start (k : Nat) : Word :=
  if k = 2 then 0x28000000#64 else if k = 10 then blockAt else if k = 11 then bufferReaderTable
    else if k = 12 then readerAt else if k = 14 then 2#64 else if k = 27 then 0x0f000000#64 else 0

/-- The memory with a buffer that has the input. -/
def filled (bs : List UInt8) : Memory :=
  let len := BitVec.ofNat 64 bs.length
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (first (parts (bs.map UInt8.toBitVec).toArray))
    readerAt input) (readerAt + 8#64) len) (readerAt + 16#64) len) (readerAt + 24#64) 0#64

private theorem over {m : Memory} {a b v : Word} (one : 8 ≤ (b - a).toNat)
    (two : (b - a).toNat + 8 ≤ 2 ^ 64) : readLE (storeLE 8 m a v) b 8 = readLE m b 8 :=
  read_agree fun x hit => ite_eq_right (by
    have hit : (x - b).toNat < 8 := hit
    bv_omega)

/-- For each short input there are a program and a memory that meet all assumptions about the block
reader. -/
theorem runs_blockDecode (bs : List UInt8) (short : bs.length ≤ 200) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      BufferAt G S m (r 12) bs ∧ Leads G.p G.lib ⟨btcdRV64BlockDecodeBase, r, m⟩
        (Returned G ⟨btcdRV64BlockDecodeBase, r, m⟩ (blockRanges r) 0x8000000
          (BlockResult G S r m bs)) := by
  have small : (bs.map UInt8.toBitVec).toArray.size ≤ 0x100000 := by simp; omega
  have fit := images_fit small
  have apart : (blockRanges start).Pairwise Apart := by
    refine List.pairwise_cons.mpr ⟨fun s mem x one two => ?_, List.pairwise_cons.mpr
      ⟨fun s mem x one two => ?_, List.pairwise_singleton _ _⟩⟩
    · have one : (x - 0x28000008#64).toNat < 32 := one
      rcases List.mem_cons.mp mem with rfl | mem
      · have two : (x - 0x0f100000#64).toNat < 128 := two
        bv_omega
      · obtain rfl := List.mem_singleton.mp mem
        have two : (x - 0x0f200000#64).toNat < 40 := two
        bv_omega
    · obtain rfl := List.mem_singleton.mp mem
      have one : (x - 0x0f100000#64).toNat < 128 := one
      have two : (x - 0x0f200000#64).toNat < 40 := two
      bv_omega
  refine (fun base => ?_) (start_ready_of (serve := fun pc => (table.lookup pc).getD id)
    (r := start) (rs := blockRanges start) (l := []) (depth := blockDepth reading + 296)
    (cost := 0x8000000) fit guard_mem (by decide) rfl (by decide) (fun s mem x hit => ?_)
    (fun _ mem => nomatch mem) (separate_of apart fun _ _ => away_nil) le_rfl)
  · have writes : Changes (blockRanges start) (first (parts (bs.map UInt8.toBitVec).toArray))
        (filled bs) := fun x off => by
      have off : ¬(x - 0x0f200000#64).toNat < 40 :=
        outside_iff.mp off (readerAt, 40) (.tail _ (.tail _ (.head _)))
      unfold filled storeLE
      rw [ite_eq_right (by bv_omega), ite_eq_right (by bv_omega), ite_eq_right (by bv_omega),
        ite_eq_right (by bv_omega)]
    have ready : Ready reading (given (parts (bs.map UInt8.toBitVec).toArray)) start (filled bs)
        (blockRanges start) [] (blockDepth reading + 296) 0x8000000 :=
      { base with
        world := base.world.stores base.able writes
        held := fun s mem => (base.held s mem).grown fun x live => by
          rwa [live_same base.able writes]
        shown := fun _ mem => nomatch mem
        room := by
          exact (room_same base.able writes).symm ▸ base.room }
    have frozen : Frozen access (first (parts (bs.map UInt8.toBitVec).toArray))
        (filled bs) := fun x fixed =>
      writes x (outside_iff.mpr fun s mem hit => fixed (base.able s mem x hit).1)
    have own {a : Word} {n : Nat} (mem : (a, n) ∈ blockRanges start) (even : a.toNat % 8 = 0)
        (fits : a.toNat + n ≤ 2 ^ 64) : Owned access.readable access.writable 8 (a, n) :=
      ⟨⟨even, fits, fun _ _ => trivial⟩, fits, fun i lt => (base.able _ mem _ (by
        change (a + BitVec.ofNat 64 i - a).toNat < n
        dsimp only at lt fits
        bv_omega)).1⟩
    have args : BlockArgs reading start :=
      ⟨own (.head _) (by decide) (by decide), own (.tail _ (.head _)) (by decide) (by decide),
        own (.tail _ (.tail _ (.head _))) (by decide) (by decide), rfl, rfl⟩
    have buffer : BufferAt reading (given (parts (bs.map UInt8.toBitVec).toArray)) (filled bs)
        readerAt bs := by
      have text := input_constant small
      refine ⟨input, bs.length, bs.length, 0, ?_, ?_, ?_, read_eight .., Nat.zero_add _, le_rfl,
        by omega, ⟨⟨Nat.mod_one _, ?_, fun _ _ => trivial⟩, fun x hit => ?_, fun j lt => ?_⟩⟩
      · exact (over (by decide) (by decide)).trans ((over (by decide) (by decide)).trans
          ((over (by decide) (by decide)).trans (read_eight ..)))
      · exact (over (by decide) (by decide)).trans ((over (by decide) (by decide)).trans
          (read_eight ..))
      · exact (over (by decide) (by decide)).trans (read_eight ..)
      · change 0x0f001000 + bs.length ≤ 2 ^ 64
        omega
      · refine text.own x ?_
        rw [List.size_toArray, List.length_map]
        rwa [BitVec.add_zero] at hit
      · have := text.mapped j (by simpa using lt)
        rw [BitVec.add_zero]
        exact this.trans (by simp [lt])
    refine ⟨reading, _, start, filled bs, buffer, leads_blockDecode (library small) args
      ((jumps_linked small).frozen frozen) ((decode_linked small).frozen frozen) ready buffer
      (by omega) ?_⟩
    have fee : reading.fee = 0x10000 := rfl
    unfold blockCost climb chunkCost
    simp only [chunkSize, fee, Nat.reduceLT, reduceIte]
    omega
  · rcases List.mem_cons.mp mem with rfl | mem
    · have hit : (x - 0x28000008#64).toNat < 32 := hit
      left
      change 0x28000000 ≤ _ ∧ _
      bv_omega
    · right
      have low : 0x0f100000 ≤ x.toNat ∧ x.toNat < 0x10000000 := by
        rcases List.mem_cons.mp mem with rfl | mem
        · have hit : (x - 0x0f100000#64).toNat < 128 := hit
          bv_omega
        · obtain rfl := List.mem_singleton.mp mem
          have hit : (x - 0x0f200000#64).toNat < 40 := hit
          bv_omega
      refine ⟨by omega, low.2, behind_free ?_⟩
      simp only [List.size_toArray, List.length_map]
      omega

/-- For each short block whose transactions have inputs, the block reader returns this block. -/
theorem runs_block (b : BtcLean.Block) (some : ∀ tx ∈ b.txs.val, slots tx ≠ [])
    (short : (Codec.encode b).length ≤ 200) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      BufferAt G S m (r 12) (Codec.encode b) ∧ Leads G.p G.lib ⟨btcdRV64BlockDecodeBase, r, m⟩
        (Returned G ⟨btcdRV64BlockDecodeBase, r, m⟩ (blockRanges r) 0x8000000 fun q heap =>
          q 10 = 0#64 ∧ ∃ N, BlockAt G (S.keep heap ((r 10, 128) :: N)) (r 10) b) := by
  obtain ⟨G, S, r, m, buffer, run⟩ := runs_blockDecode _ short
  have own := Codec.decode_encode b []
  rw [List.append_nil] at own
  refine ⟨G, S, r, m, buffer, run.mono fun t back => back.imp fun q heap result => ?_⟩
  rcases result with ⟨fine, b', rest, N, found, _, made, _⟩ | ⟨_, none⟩
  · rw [own] at found
    cases found
    exact ⟨fine, N, made⟩
  · obtain ⟨tx, mem, empty⟩ := none b [] own
    exact absurd empty (some tx mem)

/-- There is such a block. It has one transaction with one input and one output. -/
theorem exists_block : ∃ b : BtcLean.Block, b.txs.val.length = 1 ∧
    (∀ tx ∈ b.txs.val, slots tx ≠ []) ∧ (Codec.encode b).length = 141 := by
  let zero : Hash256 := ⟨List.replicate 32 0, rfl⟩
  let tx : Tx := .legacy ⟨1, ⟨[⟨⟨zero, 0xffffffff⟩, ⟨[], by decide⟩, 0xffffffff⟩], by decide⟩,
    ⟨[⟨5000000000, ⟨[], by decide⟩⟩], by decide⟩, 0⟩ (by decide)
  refine ⟨⟨⟨1, zero, zero, 1231006505, 0x1d00ffff, 0⟩, ⟨[tx], by decide⟩⟩, rfl, ?_, ?_⟩
  · intro t mem
    obtain rfl := List.mem_singleton.mp mem
    decide
  · decide +kernel

end BtcLean.Impl.ISA.RV64.Decode.Model
