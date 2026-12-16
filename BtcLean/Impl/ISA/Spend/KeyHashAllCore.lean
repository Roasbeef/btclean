import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPublicWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockAllWitness
import BtcLean.Impl.ISA.Spend.KeyHashParsedPair

/-!
  # Both Core returns for an ordinary signed input

  The two checkers read the same transaction, coin and unlocking
  items. They serialize the ordinary method-one message, return
  its digest, parse the key and signature, and continue to the
  callers of VerifyScript. The witnesses keep each checked path
  together with its final register and status values.

  Checked claims:
  * Every pair of public paths has joint return witnesses.
  * Both callers recover their registers, the same Boolean and the same status.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Both Core targets reach the indicated public verdict under their
measured call contracts for the same selected input and signature. -/
def CoreAllRuns (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (verdict : Bool) : Prop :=
  RV64.VerifySplitFixture.KeyHash.LegacyWriter.PublicAll encode sig tx i input coin hash
    signature key left right verdict ∧
  X86.Verify.SequencePool.KeyHash.PublicAll encode sig tx i input coin hash
    signature key left right verdict

/-- The actual RV64 and x86-64 returns carry the same verdict and
error code, and each caller recovers its own saved registers. -/
structure CoreAllReturns (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (verdict : Bool)
    (choices : LegacyScratch) (r : Btcd.RiscV.State) (x : X86.State) : Prop where
  /-- The RV64 helper and public results use the same verifier return. -/
  rv : RV64.VerifySplitFixture.KeyHash.LegacyWriter.AllPairResult encode sig tx i coin hash
    signature.data key.data left right verdict r
  /-- The x86-64 return uses the stated family of private scratch memories. -/
  amd : X86.Verify.SequencePool.KeyHash.AllPairResult encode sig tx i input coin hash
    signature.data key.data left right choices verdict x
  /-- Both returns restore the respective callers and their return addresses. -/
  restored : r.pc = 0x6200 ∧ x.pc = 0x5000 ∧
    RV64.GetOp.Restored RV64.VerifySequenceFixture.regs r.regs ∧
    x.fsBase = 0x6000 ∧ X86.GetOp.Restored X86.Verify.SequencePool.registers x.regs
  /-- Both registers are exactly one on success and zero on failure. -/
  values : r.regs 10 = (if verdict then 1 else 0) ∧ x.regs 0 = r.regs 10
  /-- Each caller reads zero on success and error two on failure. -/
  status : (Btcd.RiscV.readLE r.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2) ∧
    (Btcd.RiscV.readLE x.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 =
      (if verdict then 0 else 2)

/-- One RV64 execution and a matching x86-64 execution for every
scratch family reach the same result under their respective ABIs. -/
def CoreAllReadbacks (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (verdict : Bool) : Prop :=
  ∃ r, ∀ choices, ∃ x, CoreAllReturns encode sig tx i input coin hash signature key
    left right verdict choices r x

/-- Admitted service replies witness both checked caller returns,
including their exact register values, status words and restoration. -/
theorem CoreAllRuns.witness
    (runs : CoreAllRuns encode sig tx i input coin hash signature key left right verdict) :
    CoreAllReadbacks encode sig tx i input coin hash signature key left right verdict := by
  obtain ⟨r, rv, pc, kept, bit, error⟩ := runs.1.witness
  refine ⟨r, ?_⟩
  intro choices
  obtain ⟨x, amd, dest, answer, status⟩ := runs.2.witness choices
  exact ⟨x, rv, amd, ⟨pc, dest, kept, amd.restored⟩,
    ⟨bit, answer.trans bit.symm⟩, error, status⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
