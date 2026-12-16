import BtcLean.Impl.ISA.Spend.KeyHashLegacyDispatchX86
import BtcLean.Impl.ISA.Spend.KeyHashLegacyWitnessX86

/-!
  # A concrete x86-64 path through the missing-output selector

  Checked claims:
  * A successful key parse and the universal path give a concrete
    signing request, measured digest and checker dispatch.
  * The continuation is instantiated with those same three states.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {tx : Tx} {i : Nat} {input : TxIn} {hash : List UInt8}
  {signature key : Token} {method : UInt8} {verdict : Bool}

/-- This dispatch carries the selected method, checked branch and
actual digest return with zero-filled private allocation scratch. -/
def XDispatchPath (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature : Token) (method : UInt8) (j y d : X86.State) : Prop :=
  let m := verifierMemory tx.body i input input.scriptSig.code.val hash
  let scratch : Memory := fun _ => 0
  ∃ r u v q b, signature.data.getLast? = some method ∧
    LegacyHashAt m tx.body i hash signature.data method j r u ∧ SigningCut u v 75 ∧
    SingleRequest v q ∧ SingleGrant scratch q b ∧ SingleReturned b y ∧
    ShaReply.argument y.mem (y.regs 0) (y.regs 3) =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes ∧
    DispatchAt j y d

/-- The chosen stack replies supply a real dispatch state satisfying
the rest of the path whenever the public key parses successfully. -/
theorem XDispatchThrough.witness {next : X86.State → X86.State → X86.State → Prop}
    (run : XDispatchThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) :
    ∃ j y d, XDispatchPath tx i input hash signature method j y d ∧ next j y d := by
  let scratch : Memory := fun _ => 0
  obtain ⟨j, _, _, _, _, _, _, build⟩ := XLegacyThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, find⟩ := build scratch
  obtain ⟨_, _, _, _, _, _, r, _, actual, u, last, hashAt, eq, v, q, cut, ask, give⟩ :=
    find scratch
  subst actual
  obtain ⟨b, y, alloc, ret, digest, d, atCall, rest⟩ := give scratch
  exact ⟨j, y, d, ⟨r, u, v, q, b, last, hashAt, cut, ask, alloc, ret, digest, atCall⟩, rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
