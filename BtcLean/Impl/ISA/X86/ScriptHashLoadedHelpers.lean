import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.ScriptHashLoadedMemory

/-!
  # The helpers of the opcode handlers in the concrete memory

  The loader of the P2PKH proofs does not hold the functions that only the
  numeric opcodes, CHECKMULTISIG, SHA1 and the timelock opcodes call. The
  caller supplies them under the loader's own segments.

  Checked claims:
  * All helpers are at their linked addresses.
  * The fields of the transaction and of the checker stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Impl.ISA.X86.Interpreter (Helper StackHelpers)
open Verify.SequencePool (permissions parts)
open Verify.SequencePool.KeyHash (flagMemory)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8}

/-- The helpers in the order of their addresses. -/
def helperParts : List Segment :=
  [.image Helper.number.base Helper.number.image, .image Helper.push.base Helper.push.image,
    .image Helper.range.base Helper.range.image,
    .image Helper.lockTime.base Helper.lockTime.image,
    .image Helper.sequence.base Helper.sequence.image,
    .image Helper.sha1Construct.base Helper.sha1Construct.image,
    .image Helper.sha1Write.base Helper.sha1Write.image,
    .image Helper.sha1Finalize.base Helper.sha1Finalize.image]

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

/-- The helpers are mapped and executable after the loader has run. -/
theorem helpers (small : pk.length ≤ 10000) :
    StackHelpers permissions (flagMemory (carried m) empty sig pk) := fun k => by
  have listed : Segment.image k.base k.image ∈ helperParts := by
    cases k <;> simp [helperParts]
  have place : 0x20000 ≤ k.base.toNat ∧ k.base.toNat + k.image.size ≤ 2 ^ 63 := by
    cases k <;> decide +kernel
  refine ⟨fun i lt => ?_, ?_⟩
  · have byte : (k.base + BitVec.ofNat 64 i).toNat = k.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have outside : flagMemory (carried m) empty sig pk (k.base + BitVec.ofNat 64 i) =
        Core.SequenceWitness.install (carried m) empty (k.base + BitVec.ofNat 64 i) := by
      have page : ¬(k.base + BitVec.ofNat 64 i - 0x2000).toNat < 4096 := by
        rw [BitVec.toNat_sub, byte, show (0x2000 : Word).toNat = 0x2000 from rfl]
        omega
      refine (ite_eq_right page).trans (Segment.outsideWith fun s mem => ?_)
      have miss := apart_of (List.all_eq_true.mp (partsMiss small) s mem) listed
      simp only [Segment.image] at miss
      rw [BitVec.toNat_sub, byte]
      omega
    rw [outside]
    exact (Core.SequenceWitness.frame (carried m) empty).mapped
      (separate (by decide) (by omega) (.inl (le_trans (by decide) place.1)))
      (carriedMapped k) i lt
  · cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)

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
