import BtcLean.Impl.ISA.CoreNumberImages
import BtcLean.Impl.ISA.CorePushOnlyImages
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterTimelockMethods
import BtcLean.Impl.ISA.X86.ScriptHashLoadedMemory
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagLoader

/-!
  # The helpers of the opcode handlers in the concrete memory

  The loader of the P2PKH proofs does not hold the functions that only the
  numeric opcodes, CHECKMULTISIG, SHA1 and the timelock opcodes call. It also
  lacks IsPushOnly, the two jump tables and the two static numbers of the
  arithmetic opcodes and two entries of the checker's method table. The caller
  supplies them under the loader's own segments.

  Checked claims:
  * All helpers, IsPushOnly, both tables and both numbers are at their linked
    addresses.
  * The method table of the checker names Core's two timelock checks.
  * The fields of the transaction and of the checker stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Impl.ISA.X86.Interpreter (Helper StackHelpers TimelockMethods)
open Verify.SequencePool (permissions parts)
open Verify.SequencePool.KeyHash (flagMemory)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {m : Memory} {empty : Bool} {sig pk : List UInt8}

/-- The helpers, IsPushOnly, the tables, the two entries of the method table and the
numbers in the order of their addresses. -/
def helperParts : List Segment :=
  [.image Helper.number.base Helper.number.image, .image Helper.push.base Helper.push.image,
    .image Helper.range.base Helper.range.image,
    .image Helper.lockTime.base Helper.lockTime.image,
    .image Helper.sequence.base Helper.sequence.image,
    .image coreAMD64IsPushOnlyFromBase coreAMD64IsPushOnlyFrom,
    .image coreAMD64IsPushOnlyBase coreAMD64IsPushOnly,
    .image Helper.sha1Construct.base Helper.sha1Construct.image,
    .image Helper.sha1Write.base Helper.sha1Write.image,
    .image Helper.sha1Finalize.base Helper.sha1Finalize.image,
    .image coreAMD64NumberDispatchBase coreAMD64NumberDispatch,
    .field (coreAMD64TransactionCheckerSlot + 16#64) coreAMD64TransactionCheckerRelocations[3],
    .field (coreAMD64TransactionCheckerSlot + 24#64) coreAMD64TransactionCheckerRelocations[4],
    .field coreAMD64NumberOne 1,
    .field coreAMD64NumberZero 0]

/-- The caller's memory with these parts. -/
def carried (m : Memory) : Memory := Segment.loadWith m helperParts

/-- They do not overlap. -/
private theorem helpersOrdered : Segment.ordered 0 helperParts = true := by decide +kernel

/-- Each helper is mapped before the loader runs. -/
private theorem carriedMapped (k : Helper) :
    BtcLean.Impl.Btcd.RiscV.Text.Mapped k.base k.image (carried m) := by
  cases k
  · exact Segment.mappedWith (i := 0) helpersOrdered rfl
  · exact Segment.mappedWith (i := 1) helpersOrdered rfl
  · exact Segment.mappedWith (i := 2) helpersOrdered rfl
  · exact Segment.mappedWith (i := 3) helpersOrdered rfl
  · exact Segment.mappedWith (i := 4) helpersOrdered rfl
  · exact Segment.mappedWith (i := 7) helpersOrdered rfl
  · exact Segment.mappedWith (i := 8) helpersOrdered rfl
  · exact Segment.mappedWith (i := 9) helpersOrdered rfl

/-- The segment does not touch a helper. -/
private def misses (s : Segment) : Bool :=
  helperParts.all fun h => decide (s.start.toNat + s.size ≤ 2 ^ 64 ∧
    (s.start.toNat + s.size ≤ h.start.toNat ∨ h.start.toNat + h.size ≤ s.start.toNat))

/-- The test compares the addresses. -/
private theorem apart_of {s h : Segment} (miss : misses s = true) (mem : h ∈ helperParts) :
    s.start.toNat + s.size ≤ 2 ^ 64 ∧
      (s.start.toNat + s.size ≤ h.start.toNat ∨ h.start.toNat + h.size ≤ s.start.toNat) :=
  of_decide_eq_true (List.all_eq_true.mp miss h mem)

/-- No segment of the loader touches a helper. -/
private theorem partsMiss (small : pk.length ≤ 10000) : (parts pk).all misses = true := by
  have within : 7 < (parts pk).length := by
    rw [show (parts pk).length = (parts []).length from rfl]
    decide
  have before : ((parts pk).take 7).all misses = true := by
    change ((parts []).take 7).all misses = true
    decide +kernel
  have after : ((parts pk).drop 8).all misses = true := by
    change ((parts []).drop 8).all misses = true
    decide +kernel
  rw [← List.take_append_drop 7 (parts pk), List.drop_eq_getElem_cons within,
    show (parts pk)[7] = .image 0x10000 (pk.map UInt8.toBitVec).toArray from rfl,
    List.all_append, List.all_cons, before, after]
  simp only [Bool.true_and, Bool.and_true, misses, List.all_eq_true, decide_eq_true_eq,
    Segment.image, List.size_toArray, List.length_map]
  have high : ∀ h ∈ helperParts, 0x20000 ≤ h.start.toNat := by decide +kernel
  intro h mem
  have := high h mem
  rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
  omega

/-- Every part lies between the external data and the end of user space. -/
private theorem partsPlace : ∀ h ∈ helperParts,
    0x20000 ≤ h.start.toNat ∧ h.start.toNat + h.size ≤ 2 ^ 63 := by decide +kernel

/-- The loader does not change a byte of a part. -/
private theorem kept (small : pk.length ≤ 10000) {h : Segment} (listed : h ∈ helperParts) {i : Nat}
    (lt : i < h.size) : flagMemory (carried m) empty sig pk (h.start + BitVec.ofNat 64 i) =
      carried m (h.start + BitVec.ofNat 64 i) := by
  have place := partsPlace h listed
  have byte : (h.start + BitVec.ofNat 64 i).toNat = h.start.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have page : ¬(h.start + BitVec.ofNat 64 i - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, byte, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  refine ((ite_eq_right page).trans (Segment.outsideWith fun s mem => ?_)).trans
    ((Core.SequenceWitness.frame (carried m) empty).byte
      (separate (by decide) (by omega) (.inl (le_trans (by decide) place.1))) lt)
  have miss := apart_of (List.all_eq_true.mp (partsMiss small) s mem) listed
  rw [BitVec.toNat_sub, byte]
  omega

/-- An image among the parts is mapped after the loader has run. -/
theorem carriedImage (small : pk.length ≤ 10000) {a : Word} {code : Array (BitVec 8)}
    (listed : Segment.image a code ∈ helperParts)
    (before : BtcLean.Impl.Btcd.RiscV.Text.Mapped a code (carried m)) :
    BtcLean.Impl.Btcd.RiscV.Text.Mapped a code (flagMemory (carried m) empty sig pk) :=
  fun i lt => (kept small listed (i := i) lt).trans (before i lt)

/-- A word among the parts has its value. -/
theorem carriedField (small : pk.length ≤ 10000) {a v : Word} {j : Nat}
    (listed : helperParts[j]? = some (.field a v)) :
    readLE (flagMemory (carried m) empty sig pk) a 8 = v := by
  refine Eq.trans ?_ (Segment.readFieldWith (fallback := m) helpersOrdered listed)
  have same : ∀ n ≤ 8, readLE (flagMemory (carried m) empty sig pk) a n =
      readLE (carried m) a n := by
    intro n le
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE, ih (by omega)]
      exact congrArg (fun b : BitVec 8 => readLE (carried m) a n ||| (b.zeroExtend 64 <<< (8 * n)))
        (kept small (List.mem_of_getElem? listed) (i := n) le)
  exact same 8 le_rfl

/-- The helpers are mapped and executable after the loader has run. -/
theorem helpers (small : pk.length ≤ 10000) :
    StackHelpers permissions (flagMemory (carried m) empty sig pk) := fun k =>
  ⟨carriedImage small (by cases k <;> simp [helperParts]) (carriedMapped k),
    by cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)⟩

/-- So are both functions of IsPushOnly. -/
theorem pushCode (small : pk.length ≤ 10000) :
    BtcLean.Impl.Btcd.RiscV.Text.Mapped coreAMD64IsPushOnlyBase coreAMD64IsPushOnly
        (flagMemory (carried m) empty sig pk) ∧
      BtcLean.Impl.Btcd.RiscV.Text.Mapped coreAMD64IsPushOnlyFromBase coreAMD64IsPushOnlyFrom
        (flagMemory (carried m) empty sig pk) :=
  ⟨carriedImage small (by simp [helperParts]) (Segment.mappedWith (i := 6) helpersOrdered rfl),
    carriedImage small (by simp [helperParts]) (Segment.mappedWith (i := 5) helpersOrdered rfl)⟩

/-- So are the jump tables of the arithmetic opcodes. -/
theorem numberTables (small : pk.length ≤ 10000) :
    BtcLean.Impl.Btcd.RiscV.Text.Mapped coreAMD64NumberDispatchBase coreAMD64NumberDispatch
      (flagMemory (carried m) empty sig pk) :=
  carriedImage small (by simp [helperParts]) (Segment.mappedWith (i := 10) helpersOrdered rfl)

/-- The method table names Core's two timelock checks. -/
theorem timelocks (small : pk.length ≤ 10000)
    (held : Reserved H (flagMemory (carried m) empty sig pk)) :
    TimelockMethods permissions H stack (flagMemory (carried m) empty sig pk)
      coreAMD64TransactionCheckerSlot where
  lockTime := carriedField (j := 11) small rfl
  sequence := carriedField (j := 12) small rfl
  read := Verify.SequencePool.readable (by decide)
  own := held.owned (by decide)
  away := apart (.inr (by decide)) (by decide)

/-- The parts lie outside the checker and the transaction. -/
theorem carriedKeeps : Keeps Core.Legacy.region m (carried m) := by
  intro a inside
  refine Segment.outsideWith fun s mem => ?_
  have place : ∀ h ∈ helperParts, 0x5000 ≤ h.start.toNat ∧
      h.start.toNat + h.size ≤ 0x2400000 := by decide +kernel
  have := place s mem
  unfold Core.Legacy.region at inside
  rw [BitVec.toNat_sub]
  omega

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
