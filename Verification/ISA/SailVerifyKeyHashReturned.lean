import SailVerifyKeyHashMethods

/-!
  # The paired RV64 hash caller returns to EvalScript

  Keep one reached path and four independent choices of private
  scratch. The response functions use the original memory operands,
  so the result is read back from the destination passed to Finalize.

  Checked claims:
  * Every checked hash path pairs through the constructor and
    all four service calls with the same continuation.
  * The reached destination contains HASH160 of the selected key.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable [Core.CallerMemory (BitVec 64)]
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}

/-- The paired public entry and all checked caller paths surround
the four original cryptographic responses on the selected bytes. -/
def ThroughHash (sig hash signature key : List UInt8)
    (next : Word → Word → Word → Word → State → State → Prop) : Prop :=
  ∃ ptr address array fresh x, PairedWrite sig hash signature key ptr address array fresh x ∧
    ShaReply.argument x.mem (x.regs 11) (x.regs 12) = key ∧
    ∀ one, ∃ z, Finalizing sig hash signature key ptr address array fresh one x z ∧
      PairedPath (afterWrite one x) z ∧
      ∀ two, ∃ v w u, RipemdWriting sig hash signature key ptr address array fresh
        one two x z v w u ∧
        PairedPath (afterFinalize two z) v ∧ PairedPath v w ∧ PairedPath w u ∧
        ShaReply.argument u.mem (u.regs 11) (u.regs 12) = Sha256.sha256 key ∧
        ∀ three, ∃ t, RipemdFinalizing sig hash signature key ptr address array fresh
          one two three x z v w u t ∧ PairedPath (ripemdWritten three u) t ∧
          ∀ fourth, let out := ripemdFinalized fourth t
            Hashed signature key ptr address array fresh out ∧
            ShaReply.argument out.mem (t.regs 11) 20 = Hash160.hash160 key ∧
            Loaded permissions Images out.mem ∧ next ptr address array fresh x out

/-- The actual last Finalize destination reads back as the full
key digest and all executable images remain available. -/
theorem digest (images : Loaded permissions Images x.mem)
    (call : RipemdFinalizing sig hash signature key ptr address array fresh one two three
      x z v w u t) (fourth : Memory) :
    let out := ripemdFinalized fourth t
    ShaReply.argument out.mem (t.regs 11) 20 = Hash160.hash160 key ∧
    Loaded permissions Images out.mem := by
  refine ⟨?_, loaded images (fun _ _ => call.outside fourth)⟩
  have bytes := call.digest fourth
  obtain ⟨_, _, _, _, _, _, _, _, dst, _⟩ := call
  rw [dst]
  exact ShaReply.reads (by rw [Hash160.hash160_length]; rfl)
    (by rw [Hash160.hash160_length]; decide) bytes

/-- Lift the same four responses and all their independent scratch
choices to paired caller runs ending in the original continuation. -/
theorem liftHash {P : Word → Word → Word → Word → State → State → Prop}
    (size : hash.length = 20) (run : HashThrough sig hash signature key P) :
    ThroughHash sig hash signature key P := by
  obtain ⟨ptr, address, array, fresh, x, write, first⟩ := run
  have start := liftWrite size write
  have initial := start.2.1
  refine ⟨ptr, address, array, fresh, x, start, start.payload, fun one => ?_⟩
  obtain ⟨z, fin, second⟩ := first one
  obtain ⟨path, images⟩ := sha initial fin
  refine ⟨z, fin, path, fun two => ?_⟩
  obtain ⟨v, w, u, update, third⟩ := second two
  obtain ⟨entry, ctor, returned, bytes, after⟩ := ripemd images update
  refine ⟨v, w, u, update, entry, ctor, returned, bytes, fun three => ?_⟩
  obtain ⟨t, final, last⟩ := third three
  refine ⟨t, final, (finalize after final).1, fun fourth => ?_⟩
  obtain ⟨done, next⟩ := last fourth
  obtain ⟨value, kept⟩ := digest initial final fourth
  exact ⟨done, value, kept, next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.digest
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.liftHash

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
