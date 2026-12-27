import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Arena
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Extent

/-!
  # A block, the parameters and the state in one memory

  The memory has the code and the constants of Core, a block, the parameters of a
  network and a state object without a verdict. The stack lies above them, and the
  allocator has no block.

  Checked claims:
  * `bodyParts_fit`, `blockParts_fit`: this memory exists for each block of at most 4,000,000
    bytes. Core accepts no longer message.
  * `bodyParts_below`, `blockParts_below`: the stack lies above it.
  * `Holds.pow`: the bytes of the parameters for the proof of work satisfy `PowParamsAt`.
  * `block_header`, `block_txs`, `block_flag`, `block_params` and `block_state`: the objects are
    in memory.
  * `model_covers`: the library of the model meets each contract.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (PowParams)
open CoreSpend (Data)
open Wide

/-- The address of the block. The flags behind its vector are writable. -/
abbrev blockAt : Nat := 0x7fffff98

/-- The address of the data of the block. -/
abbrev dataAt : Nat := 0x2000000

/-- The address of the parameters. -/
abbrev paramsAt : Nat := 0x10000000

/-- The address of the state. -/
abbrev stateAt : Word := 0x100000000#64

/-- The end of the stack. -/
abbrev stackAt : Word := 0x200000000#64

/-- The bytes of the parameters for the proof of work. -/
def powBytes (x : PowParams) : List (BitVec 8) :=
  le 32 x.powLimit ++ (le 1 x.allowMinDifficultyBlocks.toNat ++ (le 1 x.enforceBip94.toNat ++
    (le 1 x.noRetargeting.toNat ++ (List.replicate 5 0 ++ (le 8 x.targetSpacing ++
      le 8 x.targetTimespan)))))

/-- The bytes of the parameters. The fields without a role in these checks are zero. -/
def paramsBytes (x : PowParams) : List (BitVec 8) :=
  List.replicate 216 0 ++ (powBytes x ++ (List.replicate 64 0 ++ (le 1 0 ++ List.replicate 7 0)))

/-- The ranges of a block and of a state without a verdict. -/
def bodyParts (b : BtcLean.Block) : List (Word × Array (BitVec 8)) :=
  [(BitVec.ofNat 64 blockAt,
      (headerBytes b.header ++ codeRef.vector.head dataAt b.txs.val).toArray),
    (BitVec.ofNat 64 high, Pinned.words [0#64]),
    (BitVec.ofNat 64 dataAt, (codeRef.vector.body dataAt b.txs.val).toArray),
    (stateAt, Pinned.words [0#64, stateAt + 24#64, 0#64, 0#64, 0#64, stateAt + 56#64, 0#64,
      0#64, 0#64])]

/-- The ranges of the memory with parameters for the proof of work. -/
abbrev blockParts (x : PowParams) (b : BtcLean.Block) : List (Word × Array (BitVec 8)) :=
  bodyParts b ++ [(BitVec.ofNat 64 paramsAt, (paramsBytes x).toArray)]

variable {x : PowParams} {b : BtcLean.Block} {extra : List (Word × Array (BitVec 8))}
  {m blank : Memory}

/-- They have 56 bytes. -/
theorem powBytes_length : (powBytes x).length = 56 := by
  simp only [powBytes, List.length_append, List.length_replicate, le_length]

private theorem params_length : (paramsBytes x).length = 344 := by
  simp only [paramsBytes, List.length_append, List.length_replicate, le_length, powBytes_length]

private theorem object_length : (headerBytes b.header ++
    codeRef.vector.head dataAt b.txs.val).length = 104 := by
  rw [List.length_append, headerBytes_length, codeRef.vector.head_length]
  rfl

/-- The ranges do not overlap, and there is a place for others between them. -/
theorem bodyParts_fit (small : b.size ≤ 4000000) (rest : Pinned.Separate (Pinned.sizes extra))
    (between : ∀ t ∈ extra, paramsAt ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ blockAt) :
    Fits (bodyParts b ++ extra) := by
  have data := block_extent b dataAt
  have : blockAt = 0x7fffff98 ∧ high = 0x80000000 ∧ dataAt = 0x2000000 ∧ paramsAt = 0x10000000 :=
    ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · rw [Pinned.sizes, List.map_append]
    refine List.pairwise_append.mpr ⟨?_, rest, fun s one q two => ?_⟩
    · simp only [bodyParts, List.map_cons, List.map_nil, List.size_toArray, object_length,
        Pinned.words_size, List.length_cons, List.length_nil, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies,
        implies_true, and_true, BitVec.toNat_ofNat]
      omega
    · obtain ⟨t, mem, rfl⟩ := List.mem_map.mp two
      have := between t mem
      simp only [bodyParts, List.map_cons, List.map_nil, List.size_toArray, object_length,
        Pinned.words_size, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
        or_false, BitVec.toNat_ofNat] at one
      rcases one with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · refine List.forall_mem_append.mpr ⟨?_, fun t mem => ?_⟩
    · simp only [bodyParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.size_toArray, object_length, Pinned.words_size, List.length_cons,
        List.length_nil, BitVec.toNat_ofNat]
      omega
    · have := between t mem
      omega

/-- The stack lies above the ranges. -/
theorem bodyParts_below (small : b.size ≤ 4000000)
    (below : ∀ t ∈ extra, t.1.toNat + t.2.size ≤ stackAt.toNat) :
    ∀ t ∈ bodyParts b ++ extra, t.1.toNat + t.2.size ≤ stackAt.toNat := by
  have data := block_extent b dataAt
  have : blockAt = 0x7fffff98 ∧ high = 0x80000000 ∧ dataAt = 0x2000000 := ⟨rfl, rfl, rfl⟩
  refine List.forall_mem_append.mpr ⟨?_, below⟩
  simp only [bodyParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.size_toArray, object_length, Pinned.words_size, List.length_cons, List.length_nil,
    BitVec.toNat_ofNat]
  omega

/-- The same for the parameters. -/
theorem blockParts_below (small : b.size ≤ 4000000) :
    ∀ t ∈ blockParts x b, t.1.toNat + t.2.size ≤ stackAt.toNat := by
  refine bodyParts_below small (List.forall_mem_singleton.mpr ?_)
  rw [List.size_toArray, params_length]
  change (BitVec.ofNat 64 paramsAt).toNat + 344 ≤ stackAt.toNat
  decide

/-- The ranges with the parameters do not overlap either. -/
theorem blockParts_fit (small : b.size ≤ 4000000) : Fits (blockParts x b) := by
  refine bodyParts_fit small (List.pairwise_singleton _ _) (List.forall_mem_singleton.mpr ?_)
  rw [List.size_toArray, params_length]
  exact ⟨le_rfl, by change paramsAt + 344 ≤ blockAt; decide⟩

/-- A range in the lower part has its bytes. -/
theorem Placed.holds {a : Nat} {l : List (BitVec 8)} (placed : Placed extra m)
    (mem : (BitVec.ofNat 64 a, l.toArray) ∈ extra) (some : 0 < a) (low : a + l.length ≤ high) :
    Holds m a l := by
  refine ⟨some, low, fun j lt => ?_⟩
  have := placed _ mem j (by simpa using lt)
  rw [BitVec.ofNat_add, this]
  simp [lt]

private theorem object (placed : Placed (bodyParts b ++ extra) m) :
    Holds m blockAt (headerBytes b.header ++ codeRef.vector.head dataAt b.txs.val) :=
  placed.holds (.head _) (by decide) (by rw [object_length]; decide)

/-- The header is in memory. -/
theorem block_header (placed : Placed (bodyParts b ++ extra) m) :
    HeaderAt access (BitVec.ofNat 64 blockAt) b.header m :=
  (object placed).left.header (by decide)

/-- So are the transactions. -/
theorem block_txs (small : b.size ≤ 4000000) (placed : Placed (bodyParts b ++ extra) m) :
    TxsAt access (BitVec.ofNat 64 blockAt + 80#64) b.txs.val m := by
  have data := block_extent b dataAt
  rw [show BitVec.ofNat 64 blockAt + 80#64 = BitVec.ofNat 64 (blockAt + 80) by decide]
  refine codeRef.vector.holds (by decide) (by decide)
    ((object placed).after (headerBytes_length _))
    (placed.holds (.tail _ (.tail _ (.head _))) (by decide) ?_)
  change 0x2000000 + _ ≤ 0x80000000
  omega

/-- The addresses of the flags of the block. -/
private theorem flags_at (o : Nat) (lt : o < 8) :
    BitVec.ofNat 64 blockAt + BitVec.ofNat 64 (104 + o) = BitVec.ofNat 64 (high + o) := by
  interval_cases o <;> decide

/-- No flag of the block is set. -/
theorem block_flag (placed : Placed (bodyParts b ++ extra) m) {P : Prop} {o : Nat} (lt : o < 8) :
    Flag access (coreHeap blank) (BitVec.ofNat 64 blockAt + BitVec.ofNat 64 (104 + o)) P m := by
  rw [flags_at o lt]
  have at_ : (BitVec.ofNat 64 (high + o)).toNat = high + o := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    change 2 ^ 31 + o < _
    omega
  have bound : high = 2 ^ 31 := rfl
  refine ⟨owned_high (Nat.mod_one _) (by omega) (by omega), arena_owned (by omega), fun set => ?_⟩
  refine absurd ?_ set
  have := placed _ (.tail _ (.head _)) o
    (by rw [Pinned.words_size]; exact lt)
  have zero : (Pinned.words [0#64])[o]! = 0#8 := by interval_cases o <;> decide
  rw [readLE, BitVec.add_zero, BitVec.ofNat_add, this, zero]
  simp [readLE]

/-- The state has no verdict. -/
theorem block_state (placed : Placed (bodyParts b ++ extra) m) :
    FreshState access (coreHeap blank) stateAt m := by
  have words := placed _ (.tail _ (.tail _ (.tail _ (.head _))))
  have read (i : Nat) (lt : i < 9) := Pinned.read_words words (i := i) lt
  refine ⟨owned_high (by decide) (by decide) (by decide), arena_owned (by decide), ?_, read 1
    (by decide), read 5 (by decide)⟩
  have none (i : Nat) (lt : i < 4) :
      m (stateAt + BitVec.ofNat 64 i) = 0 :=
    (words i (by rw [Pinned.words_size]; exact lt.trans (by decide))).trans
      (by interval_cases i <;> decide)
  simp only [readLE, none 0 (by decide), none 1 (by decide), none 2 (by decide),
    none 3 (by decide)]
  decide

/-- The bytes of a long number. -/
theorem Holds.long {m : Memory} {n v : Nat} {a : Nat} (h : Holds m a (le n v)) :
    Symbolic.number m (BitVec.ofNat 64 a) n = v % 256 ^ n := h.written.long

/-- The bytes of the parameters for the proof of work. -/
theorem Holds.pow {m : Memory} {a : Nat} (even : a % 8 = 0) (h : Holds m (a + 216) (powBytes x))
    (limit : x.powLimit < 2 ^ 256) (positive : 0 < x.targetSpacing)
    (whole : x.targetSpacing ≤ x.targetTimespan) (short : x.targetTimespan < 2 ^ 60) :
    PowParamsAt access (BitVec.ofNat 64 a) x m := by
  have h2 := h.after le_length
  have h3 := h2.after le_length
  have h4 := h3.after le_length
  have h5 := (h4.after le_length).after List.length_replicate
  have h6 := h5.after le_length
  have place (o : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 o =
    BitVec.ofNat 64 (a + o) := (BitVec.ofNat_add ..).symm
  have bit {o : Nat} {f : Bool} (h : Holds m (a + o) (le 1 f.toNat)) :
      readLE m (BitVec.ofNat 64 (a + o)) 1 = flag f := by
    rw [h.number (by decide) (by cases f <;> decide)]
    cases f <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, positive, whole, short⟩ <;> rw [place]
  · exact h.given (by omega) powBytes_length.ge
  · rw [h.left.long, Nat.mod_eq_of_lt (limit.trans_eq (by decide))]
  · exact bit h2.left
  · exact bit h3.left
  · exact bit h4.left
  · exact h5.left.number (by decide) (by omega)
  · exact h6.number (by decide) (by omega)

/-- The parameters are in memory. -/
theorem block_params (placed : Placed (blockParts x b) m) (limit : x.powLimit < 2 ^ 256)
    (positive : 0 < x.targetSpacing) (whole : x.targetSpacing ≤ x.targetTimespan)
    (short : x.targetTimespan < 2 ^ 60) :
    PowParamsAt access (BitVec.ofNat 64 paramsAt) x m ∧
      Given access 1 (BitVec.ofNat 64 paramsAt + 336#64, 1) ∧
      readLE m (BitVec.ofNat 64 paramsAt + 336#64) 1 = 0#64 := by
  have all : Holds m paramsAt (paramsBytes x) :=
    placed.holds (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (by decide)
      (by rw [params_length]; decide)
  have pow := all.after (n := 216) List.length_replicate
  have last := (pow.after powBytes_length).after List.length_replicate
  refine ⟨pow.left.pow (by decide) limit positive whole short, ?_, ?_⟩ <;>
    rw [← BitVec.ofNat_add]
  · exact last.given (Nat.mod_one _) (by simp)
  · exact last.left.number (by decide) (by decide)

/-- The library of the model. Its clock shows zero. -/
abbrev modelLibrary (blank : Memory) : Library := coreLibrary (coreHeap blank) (· = 0)

/-- It meets each contract. -/
theorem model_covers {blank : Memory} (k : Part) :
    (modelLibrary blank).Covers (k.library (coreHeap blank) (· = 0)) :=
  coreLibrary_covers (shows := (· = 0)) (now := 0) arena_allocator rfl (by decide) k

/-- Two ranges with a gap between them are apart. -/
theorem far_apart {a b : Word} {n k : Nat} (first : a.toNat + n ≤ 2 ^ 63)
    (second : b.toNat + k ≤ 2 ^ 63) (gap : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) :
    Apart (a, n) (b, k) := by
  intro y one two
  have one : (y - a).toNat < n := one
  have two : (y - b).toNat < k := two
  bv_omega

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
