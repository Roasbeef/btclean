import BtcLean.Impl.ISA.RV64.Parse.Model.ParseLibrary
import BtcLean.Impl.ISA.RV64.Parse.Model.ParseMemory
import BtcLean.Impl.ISA.RV64.Parse.ReadBlock

/-!
  # The assumptions about the block reader of Core can hold together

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

namespace BtcLean.Impl.ISA.RV64.Parse.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Chain.CoreModel Wide

/-- The address of the stream. -/
abbrev streamAt : Word := 0x100000000#64

/-- The address of its bytes. -/
abbrev bytesAt : Word := 0x180000000#64

/-- The address of the block. -/
abbrev objectAt : Word := 0x110000000#64

/-- The end of the stack. -/
abbrev topAt : Word := 0x200000000#64

/-- The ranges of the caller: the stream, its bytes and the empty vector of the block. -/
def readParts (bs : List UInt8) : List (Word × Array (BitVec 8)) :=
  [(streamAt, Pinned.words [bytesAt, bytesAt + BitVec.ofNat 64 bs.length,
      bytesAt + BitVec.ofNat 64 bs.length, 0]),
    (bytesAt, (bs.map UInt8.toBitVec).toArray),
    (objectAt + 80#64, Pinned.words [0, 0, 0])]

/-- The registers of the call. -/
def readRegs : Nat → Word
  | 2 => topAt
  | 10 => flagAt
  | 11 => objectAt
  | 12 => streamAt
  | _ => 0

variable {bs : List UInt8} {kind : Word}

/-- The memory of the call. -/
abbrev readMemory (bs : List UInt8) : Memory := parseFirst (readParts bs)

/-- The allocator of the call. -/
abbrev readHeap (bs : List UInt8) : Heap (Data access) := coreHeap (readMemory bs)

/-- The ranges do not overlap. -/
theorem readParts_fit (small : bs.length ≤ streamLimit) : Fits (readParts bs) := by
  unfold streamLimit at small
  constructor
  · simp only [Pinned.Separate, Pinned.sizes, readParts, List.map_cons, List.map_nil,
      List.size_toArray, List.length_map, Pinned.words_size, List.length_cons,
      List.length_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true,
      BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  · simp only [readParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.size_toArray, List.length_map, Pinned.words_size, List.length_cons,
      List.length_nil, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega

/-- The code, the library and the constants are there. -/
theorem read_host (small : bs.length ≤ streamLimit) :
    ParseHost access (parseLibrary (readHeap bs) kind) (readHeap bs) guard kind 0
      (readMemory bs) := by
  have fit := readParts_fit small
  have slot := parse_word (a := guardSlot) fit (.head _)
  have cell := parse_word (a := guard) fit (.tail _ (.head _))
  have type := parse_word (a := failTypeSlot) fit (.tail _ (.tail _ (.head _)))
  have finish := parse_word (a := failEndSlot) fit (.tail _ (.tail _ (.tail _ (.head _))))
  have item {t : Word × Array (BitVec 8)} := parse_constant (t := t) fit
  exact {
    host := {
      slot := slot.1.shown
      slotFixed := slot.1.fixed
      slotValue := slot.2
      guard := cell.1.shown
      guardFixed := cell.1.fixed
      keep := fun _ _ => parseLibrary_frozen arena_allocator
      bytes := parseLibrary_covers arena_allocator .bytes
      null := fun some => some.2 rfl }
    fail := {
      cover := parseLibrary_fail arena_allocator
      type := type.1.shown
      typeFixed := type.1.fixed
      typeValue := type.2
      finish := finish.1.shown
      finishFixed := finish.1.fixed
      finishValue := finish.2
      texts := parse_texts fit }
    heaps := parseLibrary_covers arena_allocator .heap
    code := parsers_linked fit
    known := ⟨cell.1.fixed, cell.2⟩
    rows := ⟨item (t := (coreRV64PerInputBase, coreRV64PerInput)) 0 rfl,
      item (t := (coreRV64PerOutputBase, coreRV64PerOutput)) 1 rfl,
      item (t := (coreRV64PerItemBase, coreRV64PerItem)) 2 rfl⟩
    most := ⟨item (t := (coreRV64MostInputsBase, coreRV64MostInputs)) 3 rfl,
      item (t := (coreRV64MostOutputsBase, coreRV64MostOutputs)) 4 rfl,
      item (t := (coreRV64MostItemsBase, coreRV64MostItems)) 5 rfl⟩
    low := fun x own => by
      have := own.1
      omega
    hash := ⟨parseLibrary_covers arena_allocator .sha, parse_hashers_linked fit,
      lengths_linked fit⟩ }

private theorem apart {a b : Word} {n k : Nat} (first : a.toNat + n ≤ 2 ^ 63)
    (second : b.toNat + k ≤ 2 ^ 63) (gap : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) :
    Apart (a, n) (b, k) := by
  intro y one two
  have one : (y - a).toNat < n := one
  have two : (y - b).toNat < k := two
  bv_omega

private theorem stack_at : (topAt - 5264#64).toNat = 8589929328 := by decide

/-- The ranges of the call are apart. -/
theorem read_site (small : bs.length ≤ streamLimit) :
    BlockSite access readRegs streamAt bytesAt bs.length := by
  unfold streamLimit at small
  have top := stack_at
  have bound : high = 2147483648 := by decide
  have one : streamAt.toNat = 4294967296 := by decide
  have two : bytesAt.toNat = 6442450944 := by decide
  have three : objectAt.toNat = 4563402752 := by decide
  exact {
    link := rfl
    stack := owned_high (by change (topAt - 5264#64).toNat % 16 = 0; rw [top])
      (by change _ ≤ (topAt - 5264#64).toNat; omega)
      (by change (topAt - 5264#64).toNat + _ ≤ _; omega)
    object := owned_high (a := objectAt) (by rw [three]) (by omega) (by omega)
    one := apart (a := topAt - 5264#64) (by omega) (by omega) (by omega)
    two := apart (a := topAt - 5264#64) (by omega) (by omega) (by omega)
    three := apart (a := topAt - 5264#64) (b := objectAt) (by omega) (by omega) (by omega)
    four := apart (a := objectAt) (by omega) (by omega) (by omega)
    five := apart (a := objectAt) (by omega) (by omega) (by omega) }

/-- The ranges of the call are in use. -/
theorem read_owns (small : bs.length ≤ streamLimit) :
    BlockOwns (readHeap bs) readRegs streamAt bytesAt bs.length (readMemory bs) := by
  unfold streamLimit at small
  have top := stack_at
  have two : bytesAt.toNat = 6442450944 := by decide
  exact ⟨arena_owned (a := topAt - 5264#64) (by omega),
    arena_owned (a := objectAt) (by decide), arena_owned (by decide), arena_owned (by omega)⟩

/-- The stream has the bytes. -/
theorem read_stream (small : bs.length ≤ streamLimit) :
    StreamAt access (readHeap bs) streamAt bytesAt bs.length bs (readMemory bs) := by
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
    apart (by omega) (by omega) (by omega), small⟩, owns.stream, owns.bytes, 0,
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
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word) (r : Nat → Word)
      (m : Memory) (a b : Word), ParseHost p lib H cell kind v m ∧ BlockSite p r a b bs.length ∧
        BlockOwns H r a b bs.length m ∧ StreamAt p H a b bs.length bs m ∧ r 12 = a ∧
        Given p 1 (r 10, 1) ∧ readLE m (r 10) 1 = 1#64 ∧ readLE m (r 11 + 80#64) 8 = 0#64 ∧
        readLE m (r 11 + 88#64) 8 = 0#64 ∧ readLE m (r 11 + 96#64) 8 = 0#64 ∧
        Room H m (4 * bs.length + 200 + scriptRoom) := by
  have fit := readParts_fit small
  have zeros := parse_mapped fit (.tail _ (.tail _ (.head _)))
  have field (i : Nat) (lt : i < 3) := Pinned.read_words zeros (i := i) lt
  refine ⟨access, parseLibrary (readHeap bs) kind, readHeap bs, guard, 0, readRegs, readMemory bs,
    streamAt, bytesAt, read_host small, read_site small, read_owns small, read_stream small, rfl,
    given_low (Nat.mod_one _) (by decide) (by decide), parse_flag fit, ?_,
    field 1 (by decide), field 2 (by decide), 0, arena_room ?_⟩
  · exact (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans (field 0 (by decide))
  · unfold streamLimit at small
    unfold scriptRoom units failRoom
    omega

/-- The block reader agrees with the decoder of the specification in this state. For bytes that
start with a block it returns, and the block is in memory. For all other bytes it throws. -/
theorem runs_readBlock (bs : List UInt8) (small : bs.length ≤ streamLimit) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (r : Nat → Word) (m : Memory)
      (a b : Word), StreamAt p H a b bs.length bs m ∧
      Leads p lib ⟨coreRV64ReadBlockBase, r, m⟩ (BlockParsed H r m a b (r 11) bs.length bs) := by
  obtain ⟨p, lib, H, cell, v, r, m, a, b, env, site, owns, feed, r12, flag, yes, first, last,
    stop, room⟩ := exists_readBlock bs 0 small
  exact ⟨p, lib, H, r, m, a, b, feed,
    leads_readBlock env site owns feed r12 flag yes first last stop room⟩

end BtcLean.Impl.ISA.RV64.Parse.Model
