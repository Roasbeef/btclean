import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.BlockMemory

/-!
  # A block on top of a chain in the memory of the model

  The memory has the code and the constants of Core, a block, the heights at which the rules of
  a network start, a manager with a pointer to these heights, and an index entry for each header
  of a chain. The entries have no second pointer.

  Checked claims:
  * `contextParts_fit`: this memory exists for each chain of at most 8,000,000 headers.
  * `contextParts_below`: the stack lies above it.
  * `context_branch`: the entries satisfy `BranchAt`.
  * `context_manager`: the manager and the heights satisfy `ContextBlock.ManagerAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The address of the manager. The program does not write it. -/
abbrev contextManager : Nat := 0x18000000

/-- The address of the entry for the first block. -/
abbrev chainAt : Nat := 0x20000000

/-- The address of the entry at the height `h`. -/
abbrev placeOf (h : Nat) : Nat := chainAt + 192 * h

/-- The headers with the addresses of their entries. -/
def branchOf : List BlockHeader → Branch
  | [] => []
  | x :: xs => (BitVec.ofNat 64 (placeOf xs.length), x) :: branchOf xs

/-- The bytes of an entry for the header `x` on top of `xs`, with the hash behind it. -/
def recordBytes (x : BlockHeader) (xs : List BlockHeader) : List (BitVec 8) :=
  le 8 (placeOf xs.length + 152) ++ (le 8 (branchOf xs).tip.toNat ++ (le 8 0 ++
    (le 4 xs.length ++ (List.replicate 12 0 ++ (le 32 (Pow.coreChainWork (x :: xs)) ++
      (List.replicate 20 0 ++ (le 4 x.version.toNat ++ (raw x.merkleRoot.bytes ++
        (le 4 x.time.toNat ++ (le 4 x.bits.toNat ++ (le 4 x.nonce.toNat ++
          (List.replicate 12 0 ++ (raw x.hash.bytes ++ List.replicate 8 0)))))))))))))

/-- The entries of a chain, the first block first. -/
def recordsBytes : List BlockHeader → List (BitVec 8)
  | [] => []
  | x :: xs => recordsBytes xs ++ recordBytes x xs

/-- The heights at which the rules start. The other fields between them are zero. -/
def heightBytes (P : ChainParams) : List (BitVec 8) :=
  le 4 P.bip34Height ++ (List.replicate 40 0 ++
    (le 4 P.scriptFlags.checkSequenceVerifyHeight ++ le 4 P.scriptFlags.segwitHeight))

/-- The ranges of the memory. -/
abbrev contextParts (P : ChainParams) (xs : List BlockHeader) (b : BtcLean.Block) :
    List (Word × Array (BitVec 8)) :=
  bodyParts b ++ [(BitVec.ofNat 64 (paramsAt + 88), (heightBytes P).toArray),
    (BitVec.ofNat 64 (contextManager + 1832), (le 8 paramsAt).toArray),
    (BitVec.ofNat 64 chainAt, (recordsBytes xs).toArray)]

variable {P : ChainParams} {x : BlockHeader} {xs : List BlockHeader} {b : BtcLean.Block}
  {m : Memory}

/-- The headers of the branch. -/
theorem branchOf_headers : (branchOf xs).headers = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

/-- Each header has an entry. -/
theorem branchOf_length : (branchOf xs).length = xs.length := by
  rw [← List.length_map (f := Prod.snd)]
  exact congrArg List.length branchOf_headers

private theorem record_length : (recordBytes x xs).length = 192 := by
  simp only [recordBytes, List.length_append, List.length_replicate, le_length, raw_hash]

private theorem records_length : (recordsBytes xs).length = 192 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [recordsBytes, List.length_append, ih, record_length, List.length_cons]
    ring

private theorem heights_length : (heightBytes P).length = 52 := by
  simp only [heightBytes, List.length_append, List.length_replicate, le_length]

/-- The ranges do not overlap. -/
theorem contextParts_fit (small : b.size ≤ 4000000) (few : xs.length ≤ 8000000) :
    Fits (contextParts P xs b) := by
  have : blockAt = 0x7fffff98 ∧ paramsAt = 0x10000000 ∧ contextManager = 0x18000000 ∧
    chainAt = 0x20000000 := ⟨rfl, rfl, rfl, rfl⟩
  refine bodyParts_fit small ?_ ?_
  · simp only [Pinned.Separate, Pinned.sizes, List.map_cons, List.map_nil, List.size_toArray,
      heights_length, records_length, le_length, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies,
      implies_true, and_true, BitVec.toNat_ofNat]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.size_toArray, heights_length, records_length, le_length, BitVec.toNat_ofNat]
    omega

/-- The stack lies above the ranges. -/
theorem contextParts_below (small : b.size ≤ 4000000) (few : xs.length ≤ 8000000) :
    ∀ t ∈ contextParts P xs b, t.1.toNat + t.2.size ≤ stackAt.toNat := by
  have : paramsAt = 0x10000000 ∧ contextManager = 0x18000000 ∧ chainAt = 0x20000000 :=
    ⟨rfl, rfl, rfl⟩
  refine bodyParts_below small ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.size_toArray, heights_length, records_length, le_length, BitVec.toNat_ofNat]
  omega

/-- The entry for the header `x`. -/
private theorem record_holds (few : xs.length < 2 ^ 31)
    (h : Holds m (placeOf xs.length) (recordBytes x xs)) :
    EntryAt access (BitVec.ofNat 64 (placeOf xs.length)) x (branchOf xs) m := by
  have size : (recordBytes x xs).length = 192 := record_length
  have low := h.low
  rw [size] at low
  have even : placeOf xs.length % 8 = 0 := by unfold placeOf chainAt; omega
  unfold recordBytes at h
  generalize placeOf xs.length = a at *
  have bound : high = 2 ^ 31 := rfl
  have h1 := h.after le_length
  have h2 := h1.after le_length
  have h3 := h2.after le_length
  have h4 := (h3.after le_length).after List.length_replicate
  have h5 := (h4.after le_length).after List.length_replicate
  have h6 := h5.after le_length
  have h7 := h6.after (raw_hash _)
  have h8 := h7.after le_length
  have h9 := h8.after le_length
  have h10 := (h9.after le_length).after List.length_replicate
  have given {al o n : Nat} (even : (a + o) % al = 0) (fits : o + n ≤ 192) (some : 0 < n) :
      Given access al (BitVec.ofNat 64 a + BitVec.ofNat 64 o, n) := by
    rw [← BitVec.ofNat_add]
    have at_ : (BitVec.ofNat 64 (a + o)).toNat = a + o := by
      rw [BitVec.toNat_ofNat]
      omega
    have := h.some
    exact given_low (by rwa [at_]) (by omega) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine {
    links := by simpa using given (al := 8) (o := 0) (n := 28) (by omega) (by omega) (by omega)
    total := given (o := 40) (by omega) (by omega) (by omega)
    fields := given (o := 92) (by omega) (by omega) (by omega)
    small := by rwa [branchOf_length]
    hash := ⟨_, h.left.number (by decide) (by omega), h10.left.bytesAt⟩
    previous := ?_
    skip := .inl ?_
    height := ?_
    work := ?_
    version := ?_
    root := ?_
    time := ?_
    bits := ?_
    nonce := ?_ }
  all_goals rw [← BitVec.ofNat_add]
  · rw [h1.left.number (by decide) (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact h2.left.number (by decide) (by decide)
  · rw [branchOf_length]
    exact h3.left.number (by decide) (by omega)
  · rw [branchOf_headers]
    refine h4.left.long.trans (Nat.mod_eq_of_lt ?_)
    rw [Pow.coreChainWork_eq]
    exact Nat.mod_lt _ (by decide)
  · exact h5.left.short
  · exact h6.left.spells
  · exact h7.left.short
  · exact h8.left.short
  · exact h9.left.short

private theorem records_hold (few : xs.length ≤ 8000000) (h : Holds m chainAt (recordsBytes xs)) :
    BranchAt access (branchOf xs) m := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at few
    exact ⟨record_holds (by omega) (h.after records_length), ih (by omega) h.left⟩

/-- The entries of the chain are in memory. -/
theorem context_branch (placed : Placed (contextParts P xs b) m) (few : xs.length ≤ 8000000) :
    BranchAt access (branchOf xs) m := by
  have bound : high = 2 ^ 31 ∧ chainAt = 0x20000000 := ⟨rfl, rfl⟩
  refine records_hold few (placed.holds (by simp) (by decide) ?_)
  rw [records_length]
  omega

/-- The manager and the heights are in memory. -/
theorem context_manager (placed : Placed (contextParts P xs b) m)
    (one : P.bip34Height < 2 ^ 31) (two : P.scriptFlags.checkSequenceVerifyHeight < 2 ^ 31)
    (three : P.scriptFlags.segwitHeight < 2 ^ 31) :
    ContextBlock.ManagerAt access (BitVec.ofNat 64 contextManager) (BitVec.ofNat 64 paramsAt) P
      m := by
  have pointer : Holds m (contextManager + 1832) (le 8 paramsAt) :=
    placed.holds (by simp) (by decide) (by rw [le_length]; decide)
  have heights : Holds m (paramsAt + 88) (heightBytes P) :=
    placed.holds (by simp) (by decide) (by rw [heights_length]; decide)
  have h1 := (heights.after le_length).after List.length_replicate
  refine ⟨pointer.given (al := 8) (by decide) le_length.ge, pointer.number (by decide) (by decide),
    heights.given (al := 4) (by decide) heights_length.ge, heights.left.number (by decide)
    (by omega), h1.left.number (by decide) (by omega),
    (h1.after le_length).number (by decide) (by omega), one, two, three⟩

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
