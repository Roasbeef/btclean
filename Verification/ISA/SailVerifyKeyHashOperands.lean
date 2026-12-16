import SailVerifyKeyHashCompare

/-!
  # RV64 paired hash and comparison continuations

  Each extension recovers the loaded images from the very state
  where the earlier call returned. Every comparison request has
  a legal reply and the continuation must work for all of them.

  Checked claims:
  * The checked comparison proof pairs to the same releases
    under all four scratch choices and every comparison response.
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
variable {sig hash signature key : List UInt8}
  {P Q : Word → Word → Word → Word → State → State → Prop}

/-- A continuation using the reached hash result and its loaded
images may extend any paired path without changing a response. -/
theorem ThroughHash.extend (run : ThroughHash sig hash signature key P)
    (step : ∀ ptr address array fresh x out,
      Loaded permissions Images out.mem → Hashed signature key ptr address array fresh out →
      P ptr address array fresh x out → Q ptr address array fresh x out) :
    ThroughHash sig hash signature key Q := by
  obtain ⟨ptr, address, array, fresh, x, start, bytes, first⟩ := run
  refine ⟨ptr, address, array, fresh, x, start, bytes, fun one => ?_⟩
  obtain ⟨z, fin, path, second⟩ := first one
  refine ⟨z, fin, path, fun two => ?_⟩
  obtain ⟨v, w, u, write, entry, ctor, invoke, arg, third⟩ := second two
  refine ⟨v, w, u, write, entry, ctor, invoke, arg, fun three => ?_⟩
  obtain ⟨t, final, last, returned⟩ := third three
  refine ⟨t, final, last, fun fourth => ?_⟩
  obtain ⟨done, data, kept, next⟩ := returned fourth
  exact ⟨done, data, kept, step _ _ _ _ _ _ kept done next⟩

/-- The measured operands, every permitted comparison return
and both releases follow the same paired key-hash path. -/
def ThroughOperands (sig hash signature key : List UInt8)
    (next : Word → Word → Word → Word → State → State → Prop) : Prop :=
  ThroughHash sig hash signature key fun ptr address array fresh _ out =>
    ∃ z call, PushedCommitment hash signature key ptr address array fresh out z ∧
      CheckedTrace permissions z call ∧ AtCompare hash signature key ptr address array call ∧
      PairedPath out call ∧
      ShaReply.argument call.mem (call.regs 10) (call.regs 12) = Hash160.hash160 key ∧
      ShaReply.argument call.mem (call.regs 11) (call.regs 12) = hash ∧
      (∃ t, Memcmp.Reply 20 call t) ∧
      ∀ t, Memcmp.Reply 20 call t →
        ∃ last, Removed hash signature key ptr address array t last ∧ PairedPath t last ∧
          Loaded permissions Images last.mem ∧
          last.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) ∧
          next ptr address array fresh out last

/-- The paired execution uses the same returned key digest and the
same equality decision as a checked path through both operand pops. -/
theorem liftOperands (size : hash.length = 20) (run : OperandsThrough sig hash signature key P) :
    ThroughOperands sig hash signature key P := by
  apply (liftHash size run).extend
  rintro ptr address array fresh x out images _ ⟨z, call, push, trace, req, possible, next⟩
  obtain ⟨paired, kept, left, right⟩ := compareAt images push trace req size
  refine ⟨z, call, push, trace, req, paired, left, right, possible, fun reply ok => ?_⟩
  obtain ⟨last, pops, continueRun⟩ := next reply ok
  obtain ⟨path, remain, bit⟩ := remove kept ok pops
  exact ⟨last, pops, path, remain, bit, continueRun⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ThroughHash.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.liftOperands

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
