import BtcLean.Impl.ISA.Spend.KeyHashLegacyPathX86
import BtcLean.Impl.ISA.Spend.KeyHashLegacyExecuteX86

/-!
  # A checked x86-64 return on either ECDSA outcome

  Checked claims:
  * A fixed choice of private stack witnesses the conditional service path.
  * The actual RET, caller, depth and error interface follow from that same trace.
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
def XExecutePath (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (out : X86.State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  let scratch : Memory := fun _ => 0
  ∃ j y d e f r x s t z a last,
    XDispatchPath tx i input hash signature method j y d ∧
    SelectorAt d e ∧ CryptoAt d e f ∧ CryptoAccess f ∧ CryptoReadback d f ∧
    CryptoInputs signature key f ∧ ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3)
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
theorem XLegacyExecute.witness
    (run : XLegacyExecute tx i input hash signature key method verdict)
    (passed : keyParses key.data = true) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val hash
    ∃ t, XExecutePath tx i input hash signature key method verdict t ∧
      (if verdict then Accepted live m old 0 (window 0) 0x7318 0x5000 0x6000 true t
       else Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false t) ∧
      (t.regs 0 == 0) = verdict ∧ (verdict = true → t.mem acceptedPtr = 1) := by
  let scratch : Memory := fun _ => 0
  obtain ⟨j, y, d, reached, e, f, selector, crypto, access, read, args, eq, request, reply⟩ :=
    XDispatchThrough.witness run passed
  obtain ⟨r, x, s, t, z, a, entry, grant, back, bit, caller, code, fixed, handler, path⟩ :=
    reply scratch
  obtain ⟨last, result, placed, final⟩ := path scratch
  refine ⟨result, ⟨j, y, d, e, f, r, x, s, t, z, a, last, reached, selector, crypto,
    access, read, args, eq, request, entry, grant, back, bit, caller, code, fixed, handler,
    placed, final⟩, ?_⟩
  obtain ⟨_, _, _, _, delivered⟩ := final
  exact delivered

end BtcLean.Impl.ISA.Spend.KeyHashFixture
