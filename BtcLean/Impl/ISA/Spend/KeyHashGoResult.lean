import BtcLean.Impl.ISA.Spend.KeyHashBothGo

/-!
  # The two public btcd results for every legacy hash byte

  All three execution paths use the same caller layout.
  The parser error already supplies a public return. Both
  signing branches retain the measured verification result.

  Checked claims:
  * Both nil-error tests read the same verdict from concrete final states.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open RV64.EngineWitness (old live window)

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}

set_option maxRecDepth 65536

/-- The terminal paths reflect the original parser and method
decisions. Parser rejection uses the two error exits and consumes
no signing reply. -/
def GoPaths (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop :=
  if keyParses key.data = true ∧ signatureParses signature.data.dropLast = true then
    if Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
      RVExecutePath tx i input hash signature key method verdict rv ∧
      XExecutePath tx i input hash signature key method verdict x
    else
      RVOrdinaryPath tx i input hash signature key method verdict rv ∧
      XOrdinaryPath tx i input hash signature key method verdict x
  else
    RVParseExit tx i input hash verdict rv ∧ XParseExit tx i input hash verdict x

/-- The two concrete calls reach their own public interfaces.
The nil error tests, retained success bytes and stack observations
come from the same two final states as the executed paths. -/
structure GoResult (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop where
  /-- Both paths take the measured parser and signing branch. -/
  paths : GoPaths tx i input hash signature key method verdict rv x
  /-- The RV64 caller recovers its stack and receives its final error interface. -/
  rvGo : RV64.Execute.PushReturned live
    (RV64.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash)
    old (window 0) 0x5000 0x6000 0 verdict rv
  /-- The x86-64 caller returns through the correct cleanup path. -/
  xGo :
    let m := X86.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash
    if verdict then X86.Execute.Accepted live m old 0 (window 0) 0x7318 0x5000 0x6000 true x
    else X86.Execute.Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false x
  /-- Both nil tests report the indicated verdict. -/
  nil : (rv.regs 10 == 0) = verdict ∧ (x.regs 0 == 0) = verdict
  /-- A successful call retains one true byte at the measured location in each heap. -/
  accepted : verdict = true → rv.mem RV64.EngineWitness.KeyHash.acceptedPtr = 1 ∧
    x.mem X86.EngineWitness.KeyHash.acceptedPtr = 1

/-- All three branches admit concrete returns at the two public
callers. Either parser rejection gives two nonnil errors. -/
theorem BothGo.witness (run : BothGo tx i input hash signature key method verdict) :
    ∃ rv x, GoResult tx i input hash signature key method verdict rv x := by
  unfold BothGo at run
  split at run
  · rename_i parsed
    split at run
    · rename_i special
      obtain ⟨rv, pathR, retR, heldR⟩ := run.1.witness parsed.1
      obtain ⟨x, pathX, retX, nilX, heldX⟩ := run.2.witness parsed.1
      refine ⟨rv, x, ?_, retR, retX, ⟨retR.2.2.2.2.2.2, nilX⟩,
        fun ok => ⟨heldR ok, heldX ok⟩⟩
      rw [GoPaths, ite_eq_left parsed, ite_eq_left special]
      exact ⟨pathR, pathX⟩
    rename_i regular
    obtain ⟨rv, pathR, retR, nilR, heldR⟩ := run.1.witness parsed.1
    obtain ⟨x, pathX, retX, nilX, heldX⟩ := run.2.witness parsed.1
    refine ⟨rv, x, ?_, retR, retX, ⟨nilR, nilX⟩, fun ok => ⟨heldR ok, heldX ok⟩⟩
    rw [GoPaths, ite_eq_left parsed, ite_eq_right regular]
    exact ⟨pathR, pathX⟩
  rename_i bad
  obtain ⟨rfl, first, second⟩ := run
  obtain ⟨rv, pathR, nilR⟩ := first.witness
  obtain ⟨x, pathX, nilX⟩ := second.witness
  have paths : GoPaths tx i input hash signature key method false rv x := by
    rw [GoPaths, ite_eq_right bad]
    exact ⟨pathR, pathX⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, retR, _⟩ := pathR
  obtain ⟨_, _, _, _, _, _, _, _, _, retX, _⟩ := pathX
  exact ⟨rv, x, paths, retR, retX, ⟨nilR, nilX⟩, by simp⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
