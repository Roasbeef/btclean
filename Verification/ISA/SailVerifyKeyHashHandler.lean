import SailVerifyKeyHashPositive
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBound

/-!
  # A paired path to the RV64 CHECKSIG handler

  Checked claims:
  * The earlier choices remain universally quantified and have
    a witness tied to the measured digest and comparison state.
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
  {s t v z : State} {P Q : Word → Word → Word → State → Prop}

/-- The successful comparison releases the Boolean and reads
the final token, retaining the checked and paired paths together. -/
def AtHandler (hash signature key : List UInt8) (ptr address array : Word)
    (s z : State) : Prop :=
  (∃ t v, Decided hash signature key ptr address array s t ∧
    EqualSuccess hash signature key ptr address array t v ∧ CheckedTrace permissions v z) ∧
    Entered hash [(ptr, signature), (address, key)] array 4 4
      (0x10000 + 25) 172 2240 z ∧ PairedPath s z ∧ Loaded permissions Images z.mem

/-- Every admitted hash and comparison response carries the same
two operands into the checked handler and on to its continuation. -/
def ThroughHandler (sig hash signature key : List UInt8)
    (next : Word → Word → Word → State → Prop) : Prop :=
  ThroughOperands sig hash signature key fun ptr address array _ _ s =>
    ∃ z, AtHandler hash signature key ptr address array s z ∧ next ptr address array z

/-- Lift the original CHECKSIG execution without changing any
of the earlier caller or service choices. -/
theorem liftHandler (size : hash.length = 20)
    (run : CheckSigThrough sig hash signature key P) :
    ThroughHandler sig hash signature key P := by
  apply (liftOperands size run).extend
  rintro ptr address array fresh out s images _ ⟨t, v, z, test, pass, read, entered, next⟩
  obtain ⟨steps, kept⟩ := positive images test pass read entered
  exact ⟨z, ⟨⟨t, v, test, pass, read⟩, entered, steps, kept⟩, next⟩

/-- Extend every checked continuation using the image and
the actual entered state at the fourth counted opcode. -/
theorem ThroughHandler.extend (h : ThroughHandler sig hash signature key P)
    (step : ∀ {ptr address array s z}, AtHandler hash signature key ptr address array s z →
      P ptr address array z → Q ptr address array z) :
    ThroughHandler sig hash signature key Q := by
  apply ThroughOperands.extend h
  rintro _ _ _ _ _ _ _ _ ⟨z, arrived, more⟩
  exact ⟨z, arrived, step arrived more⟩

/-- The measured call and four replies witness a single
post-comparison path to the checked CHECKSIG handler. -/
theorem ThroughHandler.witness (h : ThroughHandler sig hash signature key P) :
    ∃ ptr address array fresh x out s z,
      Observed sig hash signature key ptr address array fresh x out s ∧
      AtHandler hash signature key ptr address array s z ∧ P ptr address array z := by
  obtain ⟨ptr, address, array, fresh, x, out, s, observed, _, _, _, z, arrived, next⟩ :=
    ThroughOperands.witness h
  exact ⟨ptr, address, array, fresh, x, out, s, z, observed, arrived, next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.liftHandler
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ThroughHandler.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ThroughHandler.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
