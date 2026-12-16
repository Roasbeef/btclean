import BtcLean.Impl.ISA.Spend.KeyHashBadShape
import BtcLean.Impl.ISA.Spend.KeyHashFourObserved

/-!
  # Four public calls on a matching malformed key

  A malformed SEC1 tag or length stops both btcd parsers. Core
  returns a false item in the interpreter before reaching the
  signing code. The verifier then returns a false result.

  Checked claims:
  * The same payloads yield four actual returns, with both Core status words equal to two.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open SpendImages EvalImages

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

set_option maxRecDepth 65536


open RV64 RV64.VerifySequencePool RV64.VerifySequenceFixture in
/-- A false CHECKSIG result in the RV64 locking script reaches
the empty stack cleanup and returns to the public caller. -/
def RVShapeExit (hash signature key : List UInt8) (rc : Btcd.RiscV.State) : Prop :=
  ∃ ptr address array s t start back,
    RV64.VerifySplitFixture.KeyHash.FalseEval hash signature key ptr address array s t ∧
    CheckedTrace permissions t start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
    Verify.StackDeleted permissions live respond coreRV64VerifyScriptBase RV64.VerifyWitness.sp
      array 4 [] start back ∧ Returns permissions back (· = rc)

open X86 X86.Verify X86.Verify.SequencePool in
/-- The x86-64 false item passes through the checked cleanup
and the final RET of the public verifier. -/
def XShapeExit (hash signature key : List UInt8) (xc : X86.State) : Prop :=
  ∃ array ptr address target u t start back,
    X86.Verify.SequencePool.KeyHash.FalseEval hash signature key ptr address array target u t ∧
    CheckedTrace permissions t start ∧ start.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase X86.VerifyWitness.sp
      array 4 [] start back ∧
    Returns permissions back (· = xc)

/-- The malformed key causes two checked parser exits and two
false verifier returns on the same signature and key bytes. -/
def BadShapePaths (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (rv : Btcd.RiscV.State) (x : X86.State)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  BadShapeRejections tx i input hash signature key false ∧
    RVParseExit tx i input hash false rv ∧ XParseExit tx i input hash false x ∧
    RVShapeExit hash signature.data key.data rc ∧ XShapeExit hash signature.data key.data xc

/-- The shape failure paths have actual caller states with two
non-nil Go interfaces, two zero registers and two status words of two. -/
theorem BadShapeRejections.witness
    (runs : BadShapeRejections tx i input hash signature key false) :
    ∃ rv x rc xc, BadShapePaths tx i input hash signature key rv x rc xc ∧
      PublicVerdicts tx i input hash false rv x rc xc := by
  obtain ⟨rv, r, _⟩ := runs.1.witness
  obtain ⟨x, y, _⟩ := runs.2.1.witness
  obtain ⟨ptr, addr, ar, s, t, start, back, rc, eval, path, entry, del, ret, pc, kept, bit,
    status, _⟩ := runs.2.2.1.witness
  obtain ⟨a, p, k, target, u, v, w, b, xc, run, trace, link, deleted, returned, dec, xpc, xb,
    xe⟩ := runs.2.2.2.witness
  exact ⟨rv, x, rc, xc, ⟨runs, r, y, ⟨ptr, addr, ar, s, t, start, back, eval, path, entry,
    del, ret⟩, a, p, k, target, u, v, w, b, run, trace, link, deleted, returned⟩,
    .ofParse r y ⟨pc, kept, bit, status⟩ ⟨xpc, dec.2.1, dec.2.2.1, xb, xe⟩⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
