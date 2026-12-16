import BtcLean.Impl.ISA.Spend.KeyHashAllCoreAgreement
import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicRV64
import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicX86

/-!
  # Four public return paths for a SIGHASH_ALL spend

  The Go callers observe the nil error test. Core returns a Boolean
  and reports the status separately. The paths share the two unlocking
  items, the selected input, the coin and the verification result.

  Checked claims:
  * Each set of four universal claims admits joint return witnesses.
  * The four caller tests agree, including for every Core x86-64 scratch choice.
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

open RV64.EngineWitness (old live window)

/-- Both btcd interpreters and both Core verifiers reach the stated
verdict for every private scratch choice covered by their service contracts. -/
def AllPairRuns (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (verdict : Bool) : Prop :=
  RVOrdinaryExecute tx i input hash signature key 1 verdict ∧
  XOrdinaryExecute tx i input hash signature key 1 verdict ∧
  CoreAllRuns encode sig tx i input coin hash signature key left right verdict

/-- The btcd return witnesses include the actual error interface, the
restored stack and the successful final stack byte. Both Core returns
carry the same Boolean and their corresponding status words. -/
def AllPairReadbacks (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (verdict : Bool) : Prop :=
  let m := RV64.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash
  let n := X86.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash
  ∃ rv x rc, RVOrdinaryPath tx i input hash signature key 1 verdict rv ∧
    XOrdinaryPath tx i input hash signature key 1 verdict x ∧
    RV64.Execute.PushReturned live m old (window 0) 0x5000 0x6000 0 verdict rv ∧
    (if verdict then X86.Execute.Accepted live n old 0 (window 0) 0x7318 0x5000 0x6000 true x
     else X86.Execute.Rejected live n old 0 (window 0) 0x7318 0x5000 0x6000 false x) ∧
    (verdict = true → rv.mem RV64.EngineWitness.KeyHash.acceptedPtr = 1 ∧
      x.mem X86.EngineWitness.KeyHash.acceptedPtr = 1) ∧
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧
    (rv.regs 10 == 0) = verdict ∧ (x.regs 0 == 0) = verdict ∧
    ∀ choices : LegacyScratch, ∃ xc,
      CoreAllReturns encode sig tx i input coin hash signature key left right verdict
        choices rc xc ∧ (rc.regs 10 == 1) = verdict ∧ (xc.regs 0 == 1) = verdict

/-- Zero private scratch in btcd gives concrete paths to the two
callers. Both nil tests equal the Boolean read from either Core return. -/
theorem AllPairRuns.witness
    (runs : AllPairRuns encode sig tx i input coin hash signature key left right verdict)
    (good : keyParses key.data = true) :
    AllPairReadbacks encode sig tx i input coin hash signature key left right verdict := by
  obtain ⟨rv, pathR, retR, nilR, heldR⟩ := runs.1.witness good
  obtain ⟨x, pathX, retX, nilX, heldX⟩ := runs.2.1.witness good
  obtain ⟨rc, core⟩ := runs.2.2.witness
  have entry : x.pc = 0x5000 := by
    cases verdict <;> exact retX.1
  refine ⟨rv, x, rc, pathR, pathX, retR, retX, fun ok => ⟨heldR ok, heldX ok⟩,
    retR.1, entry, nilR, nilX, ?_⟩
  intro choices
  obtain ⟨xc, reached⟩ := core choices
  refine ⟨xc, reached, ?_⟩
  rw [reached.values.2, reached.values.1]
  cases verdict <;> decide

end BtcLean.Impl.ISA.Spend.KeyHashFixture
