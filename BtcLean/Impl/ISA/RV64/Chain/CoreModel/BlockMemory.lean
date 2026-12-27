import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Arena
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Extent

/-!
  # A block, the parameters and the state in one memory

  The memory has the code and the constants of Core, a block, the parameters of a
  network and a state object without a verdict. The stack lies above them, and the
  allocator has no block.

  Checked claims:
  * `blockParts_fit`: this memory exists for each block of at most 4,000,000 bytes. Core
    accepts no longer message.
  * `block_header`, `block_txs`, `block_flag`, `block_params` and `block_state`: the objects are
    in memory.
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

/-- The bytes of the parameters. The fields without a role in these checks are zero. -/
def paramsBytes (x : PowParams) : List (BitVec 8) :=
  List.replicate 216 0 ++ (le 32 x.powLimit ++ (le 1 x.allowMinDifficultyBlocks.toNat ++
    (le 1 x.enforceBip94.toNat ++ (le 1 x.noRetargeting.toNat ++ (List.replicate 5 0 ++
      (le 8 x.targetSpacing ++ (le 8 x.targetTimespan ++ (List.replicate 64 0 ++
        (le 1 0 ++ List.replicate 7 0)))))))))

/-- The ranges of the memory. -/
def blockParts (x : PowParams) (b : BtcLean.Block) : List (Word × Array (BitVec 8)) :=
  [(BitVec.ofNat 64 blockAt,
      (headerBytes b.header ++ codeRef.vector.head dataAt b.txs.val).toArray),
    (BitVec.ofNat 64 high, Pinned.words [0#64]),
    (BitVec.ofNat 64 dataAt, (codeRef.vector.body dataAt b.txs.val).toArray),
    (BitVec.ofNat 64 paramsAt, (paramsBytes x).toArray),
    (stateAt, Pinned.words [0#64, stateAt + 24#64, 0#64, 0#64, 0#64, stateAt + 56#64, 0#64,
      0#64, 0#64])]

variable {x : PowParams} {b : BtcLean.Block} {extra : List (Word × Array (BitVec 8))}

private theorem params_length : (paramsBytes x).length = 344 := by
  simp only [paramsBytes, List.length_append, List.length_replicate, le_length]

private theorem object_length : (headerBytes b.header ++
    codeRef.vector.head dataAt b.txs.val).length = 104 := by
  rw [List.length_append, headerBytes_length, codeRef.vector.head_length]
  rfl

/-- The ranges do not overlap. -/
theorem blockParts_fit (small : b.size ≤ 4000000) : Fits (blockParts x b) := by
  have data := block_extent b dataAt
  have : blockAt = 0x7fffff98 ∧ high = 0x80000000 ∧ dataAt = 0x2000000 ∧ paramsAt = 0x10000000 :=
    ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · simp only [Pinned.Separate, Pinned.sizes, blockParts, List.map_cons, List.map_nil,
      List.size_toArray, params_length, object_length, Pinned.words_size, List.length_cons,
      List.length_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true,
      BitVec.toNat_ofNat]
    omega
  · simp only [blockParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.size_toArray, params_length, object_length, Pinned.words_size, List.length_cons,
      List.length_nil, BitVec.toNat_ofNat]
    omega

private theorem holds {a : Nat} {l : List (BitVec 8)} (fit : Fits extra)
    (mem : (BitVec.ofNat 64 a, l.toArray) ∈ extra) (some : 0 < a) (low : a + l.length ≤ high) :
    Holds (first extra) a l := by
  refine ⟨some, low, fun j lt => ?_⟩
  have := extra_mapped fit mem j (by simpa using lt)
  rw [BitVec.ofNat_add, this]
  simp [lt]

private theorem object (small : b.size ≤ 4000000) : Holds (first (blockParts x b)) blockAt
    (headerBytes b.header ++ codeRef.vector.head dataAt b.txs.val) :=
  holds (blockParts_fit small) (.head _) (by decide) (by rw [object_length]; decide)

/-- The header is in memory. -/
theorem block_header (small : b.size ≤ 4000000) :
    HeaderAt access (BitVec.ofNat 64 blockAt) b.header (first (blockParts x b)) :=
  (object small).left.header (by decide)

/-- So are the transactions. -/
theorem block_txs (small : b.size ≤ 4000000) :
    TxsAt access (BitVec.ofNat 64 blockAt + 80#64) b.txs.val (first (blockParts x b)) := by
  have data := block_extent b dataAt
  rw [show BitVec.ofNat 64 blockAt + 80#64 = BitVec.ofNat 64 (blockAt + 80) by decide]
  refine codeRef.vector.holds (by decide) (by decide)
    ((object small).after (headerBytes_length _))
    (holds (blockParts_fit small) (.tail _ (.tail _ (.head _))) (by decide) ?_)
  change 0x2000000 + _ ≤ 0x80000000
  omega

/-- No flag of the block is set. -/
theorem block_flag (small : b.size ≤ 4000000) {P : Prop} {o : Nat} (lt : o < 8) :
    Flag access (coreHeap (first (blockParts x b))) (BitVec.ofNat 64 (high + o)) P
      (first (blockParts x b)) := by
  have at_ : (BitVec.ofNat 64 (high + o)).toNat = high + o := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    change 2 ^ 31 + o < _
    omega
  have bound : high = 2 ^ 31 := rfl
  refine ⟨owned_high (Nat.mod_one _) (by omega) (by omega), arena_owned (by omega), fun set => ?_⟩
  refine absurd ?_ set
  have := extra_mapped (blockParts_fit (x := x) small) (.tail _ (.head _)) o
    (by rw [Pinned.words_size]; exact lt)
  have zero : (Pinned.words [0#64])[o]! = 0#8 := by interval_cases o <;> decide
  rw [readLE, BitVec.add_zero, BitVec.ofNat_add, this, zero]
  simp [readLE]

/-- The state has no verdict. -/
theorem block_state (small : b.size ≤ 4000000) :
    FreshState access (coreHeap (first (blockParts x b))) stateAt (first (blockParts x b)) := by
  have words := extra_mapped (blockParts_fit (x := x) small)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have read (i : Nat) (lt : i < 9) := Pinned.read_words words (i := i) lt
  refine ⟨owned_high (by decide) (by decide) (by decide), arena_owned (by decide), ?_, read 1
    (by decide), read 5 (by decide)⟩
  have none (i : Nat) (lt : i < 4) : (first (blockParts x b)) (stateAt + BitVec.ofNat 64 i) = 0 :=
    (words i (by rw [Pinned.words_size]; exact lt.trans (by decide))).trans
      (by interval_cases i <;> decide)
  simp only [readLE, none 0 (by decide), none 1 (by decide), none 2 (by decide),
    none 3 (by decide)]
  decide

/-- The bytes of a long number. -/
theorem Holds.long {m : Memory} {n v : Nat} {a : Nat} (h : Holds m a (le n v)) :
    Symbolic.number m (BitVec.ofNat 64 a) n = v % 256 ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.mod_one]; rfl
  | succ n ih =>
    have split : le (n + 1) v = le n v ++ [BitVec.ofNat 8 (v >>> (8 * n))] := by
      simp [le, List.range_succ]
    rw [split] at h
    have byte := (h.after le_length).same 0 (by simp)
    rw [Nat.add_zero, List.getElem_singleton, BitVec.ofNat_add] at byte
    rw [Symbolic.number, ih h.left, byte, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.pow_mul, Nat.pow_succ 256 n, Nat.mod_mul]
    ring

/-- The parameters are in memory. -/
theorem block_params (small : b.size ≤ 4000000) (limit : x.powLimit < 2 ^ 256)
    (positive : 0 < x.targetSpacing) (whole : x.targetSpacing ≤ x.targetTimespan)
    (short : x.targetTimespan < 2 ^ 60) :
    PowParamsAt access (BitVec.ofNat 64 paramsAt) x (first (blockParts x b)) ∧
      Given access 1 (BitVec.ofNat 64 paramsAt + 336#64, 1) ∧
      readLE (first (blockParts x b)) (BitVec.ofNat 64 paramsAt + 336#64) 1 = 0#64 := by
  have all : Holds (first (blockParts x b)) paramsAt (paramsBytes x) :=
    holds (blockParts_fit small) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
      (by rw [params_length]; decide)
  have h1 := all.after (n := 216) List.length_replicate
  have h2 := h1.after le_length
  have h3 := h2.after le_length
  have h4 := h3.after le_length
  have h5 := (h4.after le_length).after List.length_replicate
  have h6 := h5.after le_length
  have h7 := (h6.after le_length).after List.length_replicate
  have place (o : Nat) : BitVec.ofNat 64 paramsAt + BitVec.ofNat 64 o =
    BitVec.ofNat 64 (paramsAt + o) := (BitVec.ofNat_add ..).symm
  have bit {o : Nat} {f : Bool} (h : Holds (first (blockParts x b)) (paramsAt + o) (le 1 f.toNat)) :
      readLE (first (blockParts x b)) (BitVec.ofNat 64 (paramsAt + o)) 1 = flag f := by
    rw [h.number (by decide) (by cases f <;> decide)]
    cases f <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, positive, whole, short⟩, ?_, ?_⟩ <;> rw [place]
  · refine h1.given (by decide) ?_
    simp only [List.length_append, le_length, List.length_replicate]
    decide
  · rw [h1.left.long, Nat.mod_eq_of_lt (limit.trans_eq (by decide))]
  · exact bit h2.left
  · exact bit h3.left
  · exact bit h4.left
  · exact h5.left.number (by decide) (by omega)
  · exact h6.left.number (by decide) (by omega)
  · exact h7.given (Nat.mod_one _) (by simp)
  · exact h7.left.number (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
