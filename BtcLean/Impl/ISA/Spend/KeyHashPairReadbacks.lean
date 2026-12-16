import BtcLean.Impl.ISA.Spend.KeyHashSinglePairFour
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicRV64
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicX86

/-!
  # Reading four P2PKH verdicts at the public returns

  The Go interfaces return a nil error on success. The two Core
  callers read one on success and zero on failure. The linked return
  states also retain the exact error reports for each ABI.

  Checked claims:
  * Each universal claim has a concrete sequence of service replies.
  * Both nil tests, both Core return registers and both Core error
    words agree with the same Boolean.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

open RV64.EngineWitness (old live window)

/-- The four reached states include the Go cleanup and error interface
and the two linked Core verification and return paths. -/
def SinglePairPaths (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (left right : List UInt8) (verdict : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  let m := RV64.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash
  let n := X86.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash
  RVExecutePath tx i input hash signature key method verdict rv ∧
  XExecutePath tx i input hash signature key method verdict x ∧
  RV64.Execute.PushReturned live m old (window 0) 0x5000 0x6000 0 verdict rv ∧
  (if verdict then X86.Execute.Accepted live n old 0 (window 0) 0x7318 0x5000 0x6000 true x
   else X86.Execute.Rejected live n old 0 (window 0) 0x7318 0x5000 0x6000 false x) ∧
  (verdict = true → rv.mem RV64.EngineWitness.KeyHash.acceptedPtr = 1 ∧
    x.mem X86.EngineWitness.KeyHash.acceptedPtr = 1) ∧
  RV64.VerifySplitFixture.KeyHash.SinglePairResult encode sig tx i coin hash
    signature.data key.data method left right verdict rc ∧
  X86.Verify.SequencePool.KeyHash.SinglePairResult encode sig tx i coin hash
    signature.data key.data method left right verdict xc

/-- Each ABI exposes the selected verdict at an actual public return.
Both Core status slots are cleared on true and contain error two on false. -/
def SinglePairReadbacks (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) : Prop :=
  ∃ rv x rc xc, SinglePairPaths encode sig tx i input coin hash signature key method
      left right verdict rv x rc xc ∧
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧
    (rv.regs 10 == 0) = verdict ∧ (x.regs 0 == 0) = verdict ∧
    (rc.regs 10 == 1) = verdict ∧ (xc.regs 0 == 1) = verdict ∧
    (Btcd.RiscV.readLE rc.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2) ∧
    (Btcd.RiscV.readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 =
      (if verdict then 0 else 2)

/-- Zero private scratch and the admissible crypto replies give four
finite returns, with the same bit read directly from every caller. -/
theorem SinglePairRuns.witness
    (runs : SinglePairRuns encode sig tx i input coin hash signature key method left right verdict)
    (good : keyParses key.data = true) :
    SinglePairReadbacks encode sig tx i input coin hash signature key method
      left right verdict := by
  obtain ⟨rv, pathR, retR, heldR⟩ := runs.1.witness good
  obtain ⟨x, pathX, retX, nilX, heldX⟩ := runs.2.1.witness good
  obtain ⟨rc, coreR, pcR, _, bitR, errorR⟩ := runs.2.2.1.witness
  obtain ⟨xc, coreX, pcX, bitX, errorX⟩ := runs.2.2.2.witness
  have entry : x.pc = 0x5000 := by
    cases verdict <;> exact retX.1
  refine ⟨rv, x, rc, xc,
    ⟨pathR, pathX, retR, retX, fun ok => ⟨heldR ok, heldX ok⟩, coreR, coreX⟩,
    retR.1, entry, pcR, pcX, retR.2.2.2.2.2.2, nilX, ?_, ?_, errorR, errorX⟩
  · rw [bitR]
    cases verdict <;> decide
  rw [bitX]
  cases verdict <;> decide

end BtcLean.Impl.ISA.Spend.KeyHashFixture
