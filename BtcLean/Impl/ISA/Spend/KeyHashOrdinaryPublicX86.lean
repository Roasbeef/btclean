import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPathX86

/-!
  # A concrete ordinary x86-64 public CHECKSIG return

  Checked claims:
  * Every universal execution with a successful public key parse admits a measured witness.
  * The actual public status and retained true byte agree with the verdict.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8} {verdict : Bool}

open RV64.EngineWitness (live)
open X86.Execute (Accepted Rejected)

/-- Zero private scratch supplies one concrete path from the selected
digest through the actual ECDSA operands, reply and final stack item
to the original public caller. -/
def XOrdinaryPath (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (out : X86.State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  let scratch : Memory := fun _ => 0
  ∃ j y d e f r x s t z a last,
    XSignerPath tx i input hash signature key method j y ∧ DispatchAt j y d ∧
    SelectorAt d e ∧ CryptoAt d e f ∧ CryptoAccess f ∧ CryptoReadback d f ∧
    OrdinaryInputs tx i hash signature key method f ∧
    ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3)
      (f.regs 7) (f.regs 6) (f.regs 9) (f.regs 10) = verdict ∧
    CryptoRequest f ∧ RemovalEntry r x j ∧ CryptoGrant scratch f s ∧
    CryptoReturned r s t ∧ t.regs 0 = parseBit verdict ∧
    CheckSigCall m sig hash signature key z a ∧ CheckSigCode a.mem ∧
    FromConstructor m i sig hash a.mem ∧ DispatchHandler a t signature ∧
    DispatchPublished m i sig hash signature verdict scratch a t last ∧
    DispatchOutcome m verdict last out

/-- A successful key parse makes the universal execution nonvacuous.
The actual caller sees the verdict, the nil or error-ten interface
and depth zero. The accepted byte remains one after a true pop. -/
theorem XOrdinaryExecute.witness
    (run : XOrdinaryExecute tx i input hash signature key method verdict)
    (passed : keyParses key.data = true) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val hash
    ∃ t, XOrdinaryPath tx i input hash signature key method verdict t ∧
      (if verdict then Accepted live m old 0 (window 0) 0x7318 0x5000 0x6000 true t
       else Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false t) ∧
      (t.regs 0 == 0) = verdict ∧ (verdict = true → t.mem acceptedPtr = 1) := by
  let scratch : Memory := fun _ => 0
  unfold XOrdinaryExecute XOrdinaryVerdictThrough at run
  obtain ⟨j, y, path, d, e, f, reached, selector, crypto, access, read, args, eq, request,
    reply⟩ := XSignerThrough.witness run passed
  obtain ⟨r, x, s, t, z, a, entry, grant, back, bit, caller, code, fixed, handler, suffix⟩ :=
    reply scratch
  obtain ⟨last, result, placed, final⟩ := suffix scratch
  refine ⟨result, ⟨j, y, d, e, f, r, x, s, t, z, a, last, path, reached, selector,
    crypto,
    access, read, args, eq, request, entry, grant, back, bit, caller, code, fixed, handler,
    placed, final⟩, ?_⟩
  obtain ⟨_, _, _, _, delivered⟩ := final
  exact delivered

end BtcLean.Impl.ISA.Spend.KeyHashFixture
