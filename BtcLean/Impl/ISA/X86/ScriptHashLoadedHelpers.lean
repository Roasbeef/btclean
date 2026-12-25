import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterTimelockMethods
import BtcLean.Impl.ISA.X86.ScriptHashLoadedMemory

/-!
  # The helpers of the opcode handlers in the concrete memory

  The loader of the P2PKH proofs does not hold the functions that only the
  numeric opcodes, CHECKMULTISIG, SHA1 and the timelock opcodes call, nor the
  entries of the method table for the last two. The caller supplies them
  under the loader's own segments.

  Checked claims:
  * All helpers are at their linked addresses.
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

/-- The helpers and the two timelock entries of the checker's method table in
the order of their addresses. -/
def helperParts : List Segment :=
  [.image Helper.number.base Helper.number.image, .image Helper.push.base Helper.push.image,
    .image Helper.range.base Helper.range.image,
    .image Helper.lockTime.base Helper.lockTime.image,
    .image Helper.sequence.base Helper.sequence.image,
    .image Helper.sha1Construct.base Helper.sha1Construct.image,
    .image Helper.sha1Write.base Helper.sha1Write.image,
    .image Helper.sha1Finalize.base Helper.sha1Finalize.image,
    .field (coreAMD64TransactionCheckerSlot + 16#64) coreAMD64TransactionCheckerRelocations[3],
    .field (coreAMD64TransactionCheckerSlot + 24#64) coreAMD64TransactionCheckerRelocations[4]]

/-- The caller's memory with the helpers. -/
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
  · exact Segment.mappedWith (i := 5) helpersOrdered rfl
  · exact Segment.mappedWith (i := 6) helpersOrdered rfl
  · exact Segment.mappedWith (i := 7) helpersOrdered rfl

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

/-- The loader keeps every byte of them. -/
private theorem kept (small : pk.length ≤ 10000) {s : Segment} (mem : s ∈ helperParts) {i : Nat}
    (lt : i < s.size) : flagMemory (carried m) empty sig pk (s.start + BitVec.ofNat 64 i) =
      carried m (s.start + BitVec.ofNat 64 i) := by
  have places : ∀ h ∈ helperParts, 0x20000 ≤ h.start.toNat ∧ h.start.toNat + h.size ≤ 2 ^ 63 := by
    decide +kernel
  have place := places s mem
  have byte : (s.start + BitVec.ofNat 64 i).toNat = s.start.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have page : ¬(s.start + BitVec.ofNat 64 i - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, byte, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  refine (ite_eq_right page).trans ((Segment.outsideWith fun h listed => ?_).trans ?_)
  · have miss := apart_of (List.all_eq_true.mp (partsMiss small) h listed) mem
    rw [BitVec.toNat_sub, byte]
    omega
  · have far : DisjointRead Core.SequenceWitness.address 24 (s.start + BitVec.ofNat 64 i) 1 :=
      separate (by decide) (by omega) (.inl (by
        rw [byte, show Core.SequenceWitness.address.toNat = 0x4900 from rfl]
        omega))
    have read := Core.SequenceWitness.frame (carried m) empty _ 1 far
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at read
    simpa using congrArg (BitVec.truncate 8) read

/-- The helpers are mapped and executable after the loader has run. -/
theorem helpers (small : pk.length ≤ 10000) :
    StackHelpers permissions (flagMemory (carried m) empty sig pk) := fun k => by
  have listed : Segment.image k.base k.image ∈ helperParts := by
    cases k <;> simp [helperParts]
  refine ⟨fun i lt => (kept small listed lt).trans (carriedMapped k i lt), ?_⟩
  cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)

/-- An entry of the method table has its value. -/
private theorem entry (small : pk.length ≤ 10000) {i : Nat} {a v : Word}
    (listed : helperParts[i]? = some (.field a v)) :
    readLE (flagMemory (carried m) empty sig pk) a 8 = v := by
  have same (n : Nat) (few : n ≤ 8) :
      readLE (flagMemory (carried m) empty sig pk) a n = readLE (carried m) a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE, ih (by omega)]
      exact congrArg (fun b : BitVec 8 => _ ||| b.zeroExtend 64 <<< _)
        (kept small (List.mem_of_getElem? listed) (i := n) (by simpa [Segment.field] using few))
  exact (same 8 le_rfl).trans (Segment.readFieldWith helpersOrdered listed)

/-- The method table names Core's two timelock checks. -/
theorem timelocks (small : pk.length ≤ 10000)
    (held : Reserved H (flagMemory (carried m) empty sig pk)) :
    TimelockMethods permissions H stack (flagMemory (carried m) empty sig pk)
      coreAMD64TransactionCheckerSlot where
  lockTime := entry (i := 8) small rfl
  sequence := entry (i := 9) small rfl
  read := Verify.SequencePool.readable (by decide)
  own := held.owned (by decide)
  away := apart (.inr (by decide)) (by decide)

/-- The helpers lie outside the checker and the transaction. -/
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
