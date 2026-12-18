import BtcLean.Impl.ISA.X86.VerifyLegacyLoader
import BtcLean.Impl.ISA.Core.SequenceWitness
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The x86-64 consensus caller

  The witness header occupies three words between the checker
  and the thread guard. The script page and ordered image table
  leave those words in the supplied memory.

  Checked claims:
  * Both witness cursors reflect the selected emptiness bit.
  * The strict DER helper is installed with the original checker.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequenceWitness (install)
open Core.Legacy
open SequencePool (parts imageIndex)
open Split (memoryWith)

variable {sig pk : List UInt8}

/-- The caller uses the original register arguments, except that
RCX now carries the complete consensus flag word. -/
def flagRegisters (flags : Script.Flags) (i : Nat) : Word :=
  if i = 1 then (Spend.coreFlagWord flags).zeroExtend 64 else registers i

/-- The caller sets the projected witness header before installing
the script objects and the ordered x86-64 image table. -/
def flagMemory (m : Memory) (empty : Bool) (sig pk : List UInt8) : Memory :=
  memoryWith (install m empty) sig pk

private def outsideWitness (s : Segment) : Bool :=
  decide (s.start.toNat + s.size ≤ 2 ^ 64 ∧
    (s.start.toNat + s.size ≤ 0x4900 ∨ 0x4918 ≤ s.start.toNat))

private theorem free {xs : List Segment}
    (small : pk.length ≤ 10000) (before : (xs.take 9).all outsideWitness)
    (data : xs[9]? = some (.image 0x10000 (pk.map UInt8.toBitVec).toArray))
    (after : (xs.drop 10).all outsideWitness) : xs.all outsideWitness = true := by
  obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp data
  rw [← List.take_append_drop 9 xs, List.drop_eq_getElem_cons within, entry,
    List.all_append, List.all_cons, before, after]
  simp only [Bool.true_and, Bool.and_true, outsideWitness, Segment.image, List.size_toArray,
    List.length_map, decide_eq_true_eq]
  rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
  omega

/-- Every image and field in the loaded sequence lies outside
the three words occupied by the witness header. -/
theorem flagMemory.room (small : pk.length ≤ 10000) (s : Segment) (mem : s ∈ parts pk) :
    DisjointRead s.start s.size Core.SequenceWitness.address 24 := by
  have ok : (parts pk).all outsideWitness = true := by
    refine free small ?_ rfl ?_
    · change ((parts []).take 9).all outsideWitness = true
      decide +kernel
    change ((parts []).drop 10).all outsideWitness = true
    decide +kernel
  have bound := List.all_eq_true.mp ok s mem
  exact (Core.SequenceWitness.apart (of_decide_eq_true bound)).flip

/-- The supplied memory and both script objects agree
with the selected witness header through its two cursor reads. -/
theorem flagMemory.cursors (m : Memory) (empty : Bool) (sig : List UInt8)
    (small : pk.length ≤ 10000) :
    let out := flagMemory m empty sig pk
    (readLE out 0x4900 8 == readLE out (0x4900 + 8) 8) = empty ∧
    (readLE out (0x4900 + 8) 8 == readLE out 0x4900 8) = empty := by
  have keep (j : Nat) (bound : j + 8 ≤ 24) :
      readLE (flagMemory m empty sig pk) (0x4900 + word j) 8 =
        readLE (install m empty) (0x4900 + word j) 8 := by
    have page := (separate (by decide) (by decide) (by decide) :
      DisjointRead 0x2000 4096 0x4900 24).field j 8 bound
    exact (Core.SplitScript.frame _ _ _ _ page).trans
      (Segment.outsideReadWith (fun s hs => (room small s hs).field j 8 bound))
  have a : readLE (flagMemory m empty sig pk) 0x4900 8 =
      readLE (install m empty) 0x4900 8 := keep 0 (by decide)
  dsimp only
  rw [a, show readLE (flagMemory m empty sig pk) (0x4900 + 8) 8 =
      readLE (install m empty) (0x4900 + 8) 8 from keep 8 (by decide)]
  exact Core.SequenceWitness.cursors m empty

/-- The helper called by the strict branch is mapped and executable
at its original address, beside the original two encoding checks. -/
theorem flagMemory.strict (m : Memory) (empty : Bool) (sig : List UInt8)
    (small : pk.length ≤ 10000) :
    Mapped coreAMD64IsValidSignatureEncodingBase coreAMD64IsValidSignatureEncoding
      (flagMemory m empty sig pk) ∧
    UserSpan permissions.executable coreAMD64IsValidSignatureEncodingBase
      coreAMD64IsValidSignatureEncoding.size :=
  ⟨Loader.mapped (i := imageIndex coreAMD64IsValidSignatureEncodingBase) (ordered small)
    rfl (Core.SplitScript.apart (by decide +kernel)), executable (by decide) (by decide +kernel)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
