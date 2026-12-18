import BtcLean.Impl.ISA.X86.VerifyUnlockFlagLoader

/-!
  # The two scripts and checker share one consensus caller

  RCX carries the full 32-bit word and RDX still points at the
  installed witness. Neither the transaction nor the checker lives
  inside the witness header.

  Checked claims:
  * The checker, script arguments and original transaction remain available.
  * The caller supplies the exact word and witness comparison.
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

variable {s t u v w first middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open Core.Legacy
open Core.SequenceWitness (install)
variable {sig pk : List UInt8}

/-- Installing the witness header before loading both scripts keeps
every supplied checker field and original transaction byte. -/
theorem flagMemory.entry (m : Memory) (empty : Bool) (flags : Script.Flags)
    (short : sig.length ≤ 3840) (small : pk.length ≤ 10000) :
    let r := flagRegisters flags
    Loader.Entry (flagMemory m empty sig pk) m sig pk (r 7) (r 6) (r 8)
      coreAMD64TransactionCheckerSlot coreAMD64CheckECDSASignatureBase
      0x831710 coreAMD64CheckECDSASignature := by
  have old := Split.legacyEntry (fallback := install m empty) short small
  refine ⟨?_, old.sigStorage, old.sigBytes, old.pkStorage, old.pkBytes,
    old.argument, old.table, old.method, old.verify, old.mapped⟩
  intro a inside
  refine (old.keep a inside).trans ?_
  have away : DisjointRead Core.SequenceWitness.address 24 a 1 := by
    unfold Core.Legacy.region at inside
    apply Core.SequenceWitness.apart
    omega
  have same := Core.SequenceWitness.frame m empty _ _ away
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The witness argument is nonnull. Its first two words agree
exactly in the empty case, for the same RCX and script pointers
as the checked ABI. -/
theorem flagMemory.arguments (m : Memory) (empty : Bool) (flags : Script.Flags)
    (sig : List UInt8) (small : pk.length ≤ 10000) :
    let r := flagRegisters flags
    let out := flagMemory m empty sig pk
    r 1 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    r 2 = Core.SequenceWitness.address ∧ r 2 ≠ 0 ∧
    (readLE out (r 2) 8 == readLE out (r 2 + 8) 8) = empty ∧
    (readLE out (r 2 + 8) 8 == readLE out (r 2) 8) = empty :=
  ⟨rfl, rfl, by change (0x4900 : Word) ≠ 0; decide, cursors m empty sig small⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
