import BtcLean.Impl.ISA.X86.Chain.CoreModel.CallMemory
import BtcLean.Impl.ISA.X86.Parse.Model.ParseLibrary
import BtcLean.Impl.ISA.X86.Parse.Model.ParseMemory
import BtcLean.Impl.ISA.X86.Parse.ReadBlock

/-!
  # The assumptions about the block reader on x86-64 can hold together

  The theorem about `CBlock::Unserialize` of Core assumes contracts for the outside functions,
  loaded code and a caller that has prepared a call. This module gives one library, one memory
  and one allocator with all of this. The bytes in the stream are free. So the assumptions do
  not contradict each other.

  Checked claims:
  * `exists_readBlock`: all assumptions of `leads_readBlock` hold at once, for each string of at
    most 4,000,000 bytes. Core accepts no longer message.
  * `runs_readBlock`: in this state the function returns a block exactly if the decoder of the
    specification does, and throws otherwise.
-/

namespace BtcLean.Impl.ISA.X86.Parse.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (Fits access arena_owned arena_room coreHeap far_apart
  given_low
  high owned_high)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt scriptRoom streamLimit failRoom)
open BtcLean.Impl.ISA.Symbolic
open Chain Chain.CoreModel Wide

/-- The address of the stream. -/
abbrev streamAt : Word := 0x100000000#64

/-- The address of its bytes. -/
abbrev bytesAt : Word := 0x180000000#64

/-- The address of the block. -/
abbrev objectAt : Word := 0x110000000#64

/-- The ranges of the caller: the stream, its bytes, the empty vector of the block and the
return address. -/
def readParts (bs : List UInt8) : List (Word × Array (BitVec 8)) :=
  [(streamAt, Pinned.words [bytesAt, bytesAt + BitVec.ofNat 64 bs.length,
      bytesAt + BitVec.ofNat 64 bs.length, 0]),
    (bytesAt, (bs.map UInt8.toBitVec).toArray),
    (objectAt + 80#64, Pinned.words [0, 0, 0]),
    (entryAt, Pinned.words [0])]

/-- The registers of the call. -/
def readRegs : Nat → Word
  | 2 => streamAt
  | 4 => entryAt
  | 6 => objectAt
  | 7 => flagAt
  | _ => 0

variable {bs : List UInt8} {kind : Word}

/-- The memory of the call. -/
abbrev readMemory (bs : List UInt8) : Memory := parseFirst (readParts bs)

/-- The allocator of the call. -/
abbrev readHeap (bs : List UInt8) : Heap (UserData rights) := coreHeap (readMemory bs)

/-- The ranges do not overlap. -/
theorem readParts_fit (small : bs.length ≤ streamLimit) : Fits (readParts bs) := by
  unfold streamLimit at small
  have top : (entryAt : Word).toNat = 8589934600 := by decide
  constructor
  · simp only [Pinned.Separate, Pinned.sizes, readParts, List.map_cons, List.map_nil,
      List.size_toArray, List.length_map, Pinned.words_size, List.length_cons,
      List.length_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true,
      BitVec.toNat_ofNat, BitVec.toNat_add, top]
    omega
  · simp only [readParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.size_toArray, List.length_map, Pinned.words_size, List.length_cons,
      List.length_nil, BitVec.toNat_ofNat, BitVec.toNat_add, top]
    omega

/-- A constant of one word. -/
private theorem read_literal (small : bs.length ≤ streamLimit) (i : Nat) {a v : Word}
    {image : Array (BitVec 8)} (at_ : parseConstants[i]? = some (a, image))
    (same : image = Pinned.words [v]) : Literal rights a v (readMemory bs) := by
  have own := parse_constant (readParts_fit small) i at_
  subst same
  refine ⟨own.1.shown, own.1.fixed, ?_⟩
  exact (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans
    (Pinned.read_words (l := [v]) own.2 (i := 0) Nat.one_pos)

/-- The code, the library and the constants are there. -/
theorem read_host (small : bs.length ≤ streamLimit) :
    ParseHost rights (parseLibrary (readHeap bs) kind) (readHeap bs) thread kind 0
      (readMemory bs) := by
  have fit := readParts_fit small
  have cell := parse_word (a := thread + 40#64) fit (.head _)
  exact {
    host := Chain.CoreModel.host (fun _ _ => parseLibrary_frozen core_allocator)
      (parseLibrary_covers core_allocator .bytes)
    fail := ⟨parseLibrary_fail core_allocator, parse_texts fit⟩
    heaps := parseLibrary_covers core_allocator .heap
    code := parsers_linked fit
    known := ⟨cell.1.fixed, cell.2⟩
    tail := read_literal small 0 rfl (by decide)
    counts := read_literal small 1 rfl (by decide)
    hash := ⟨parseLibrary_covers core_allocator .sha, parse_hashers_linked fit,
      lengths_linked fit⟩ }

private theorem stack_at : (entryAt - 5112#64).toNat = 8589929488 := by decide

/-- The ranges of the call are apart. -/
theorem read_site (small : bs.length ≤ streamLimit) :
    BlockSite rights readRegs (readLE (readMemory bs) entryAt 8) streamAt bytesAt bs.length := by
  have fit := readParts_fit small
  have return_ := parse_mapped fit (.tail _ (.tail _ (.tail _ (.head _))))
  have link : readLE (readMemory bs) entryAt 8 = 0#64 :=
    (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans
      (Pinned.read_words (l := [0]) return_ (i := 0) Nat.one_pos)
  unfold streamLimit at small
  have top := stack_at
  have bound : high = 2147483648 := by decide
  have one : streamAt.toNat = 4294967296 := by decide
  have two : bytesAt.toNat = 6442450944 := by decide
  have three : objectAt.toNat = 4563402752 := by decide
  exact {
    link := by rw [link]; change (0#64).toNat < 2 ^ 47; decide
    stack := owned_high (a := entryAt - 5112#64) (by rw [top]) (by omega) (by omega)
    object := owned_high (a := objectAt) (by rw [three]) (by omega) (by omega)
    one := far_apart (a := entryAt - 5112#64) (by omega) (by omega) (by omega)
    two := far_apart (a := entryAt - 5112#64) (by omega) (by omega) (by omega)
    three := far_apart (a := entryAt - 5112#64) (b := objectAt) (by omega) (by omega) (by omega)
    four := far_apart (a := objectAt) (by omega) (by omega) (by omega)
    five := far_apart (a := objectAt) (by omega) (by omega) (by omega) }

/-- The ranges of the call are in use. -/
theorem read_owns (small : bs.length ≤ streamLimit) :
    BlockOwns (readHeap bs) readRegs streamAt bytesAt bs.length (readMemory bs) := by
  unfold streamLimit at small
  have top := stack_at
  have two : bytesAt.toNat = 6442450944 := by decide
  exact ⟨arena_owned (a := entryAt - 5112#64) (by omega),
    arena_owned (a := objectAt) (by decide), arena_owned (by decide), arena_owned (by omega)⟩

/-- The stream has the bytes. -/
theorem read_stream (small : bs.length ≤ streamLimit) :
    StreamAt (user rights) (readHeap bs) streamAt bytesAt bs.length bs (readMemory bs) := by
  have fit := readParts_fit small
  have owns := read_owns small
  have words := parse_mapped fit (.head _)
  have bytes := parse_mapped fit (.tail _ (.head _))
  have field (i : Nat) (lt : i < 4) := Pinned.read_words words (i := i) lt
  unfold streamLimit at small
  have bound : high = 2147483648 := by decide
  have two : bytesAt.toNat = 6442450944 := by decide
  have one : streamAt.toNat = 4294967296 := by decide
  have data : Owned access.readable access.writable 1 (bytesAt, bs.length) :=
    owned_high (Nat.mod_one _) (by omega) (by omega)
  refine ⟨⟨owned_high (by decide) (by decide) (by decide), data.1,
    far_apart (by omega) (by omega) (by omega), small⟩, owns.stream, owns.bytes, 0,
    by omega, ?_, ?_, ?_, fun i lt => ?_⟩
  · exact (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans (field 0 (by decide))
  · rw [Nat.zero_add]
    exact field 1 (by decide)
  · exact field 3 (by decide)
  · have byte := bytes i (by simpa using lt)
    dsimp only at byte
    rw [BitVec.add_zero, Tokenizer.word]
    refine byte.trans ?_
    simp [lt]

/-- All assumptions of the theorem about the block reader hold together. -/
theorem exists_readBlock (bs : List UInt8) (kind : Word) (small : bs.length ≤ streamLimit) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word) (r : Nat → Word)
      (m : Memory) (a b : Word), ParseHost p lib H fs kind v m ∧
        BlockSite p r (readLE m (r 4) 8) a b bs.length ∧ BlockOwns H r a b bs.length m ∧
        StreamAt (user p) H a b bs.length bs m ∧ r 2 = a ∧ Forward r ∧
        Given (user p) 1 (r 7, 1) ∧ readLE m (r 7) 1 = 1#64 ∧ readLE m (r 6 + 80#64) 8 = 0#64 ∧
        readLE m (r 6 + 88#64) 8 = 0#64 ∧ readLE m (r 6 + 96#64) 8 = 0#64 ∧
        Room H m (4 * bs.length + 200 + scriptRoom) := by
  have fit := readParts_fit small
  have zeros := parse_mapped fit (.tail _ (.tail _ (.head _)))
  have field (i : Nat) (lt : i < 3) := Pinned.read_words zeros (i := i) lt
  refine ⟨rights, parseLibrary (readHeap bs) kind, readHeap bs, thread, 0, readRegs,
    readMemory bs, streamAt, bytesAt, read_host small, read_site small, read_owns small,
    read_stream small, rfl, rfl, given_low (Nat.mod_one _) (by decide) (by decide),
    parse_flag fit, ?_, field 1 (by decide), field 2 (by decide), 0, arena_room ?_⟩
  · exact (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans (field 0 (by decide))
  · unfold streamLimit at small
    unfold scriptRoom units failRoom
    omega

/-- The block reader agrees with the decoder of the specification in this state. For bytes that
start with a block it returns, and the block is in memory. For all other bytes it throws. -/
theorem runs_readBlock (bs : List UInt8) (small : bs.length ≤ streamLimit) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
      (m : Memory) (a b : Word), StreamAt (user p) H a b bs.length bs m ∧
      ∀ f, Leads p lib ⟨coreAMD64ReadBlockBase, r, f, m, fs⟩
        (BlockParsed H r f m fs a b bs.length bs) := by
  obtain ⟨p, lib, H, fs, v, r, m, a, b, env, site, owns, feed, r2, df, flag, yes, first, last,
    stop, room⟩ := exists_readBlock bs 0 small
  exact ⟨p, lib, H, fs, r, m, a, b, feed,
    fun _ => leads_readBlock env site owns feed r2 df flag yes first last stop room⟩

end BtcLean.Impl.ISA.X86.Parse.Model
