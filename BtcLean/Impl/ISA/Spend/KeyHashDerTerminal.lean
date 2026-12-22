import BtcLean.Impl.ISA.Spend.KeyHashEncodingDecision
import BtcLean.Impl.ISA.RV64.EngineWitnessDerExecution
import BtcLean.Impl.ISA.X86.EngineWitnessDerExecution

/-!
  # The same typed signature failure on both btcd targets

  Keep the two reached hash outcomes, argument vectors and method byte on
  their original paths. The classifier uses the same signature for both
  binaries. The three service replies per architecture choose independent
  private bytes.

  Checked claims:
  * A nonempty non-strict signature has a classifier result.
  * For every six scratch choices the selected checks return the classified
    error through both public Execute interfaces.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags} {fault : DerFailure}

variable {mr mx rl rr xl xr : Memory} {body : TxBody} {sig : List UInt8}
  {method : UInt8} {rv z rf t p a c : Btcd.RiscV.State} {x w xf v q b d : X86.State}

/-- The real CHECKSIG calls and the original two encoding requests reach
the measured public returns with the same fault and supplied nil test. -/
structure DerTerminal (mr mx : Memory) (flags : Flags) (i : Nat)
    (signature : Token) (method : UInt8) (rf : Btcd.RiscV.State) (xf : X86.State)
    (p : Btcd.RiscV.State) (q : X86.State) (a : Btcd.RiscV.State) (b : X86.State)
    (c : Btcd.RiscV.State) (d : X86.State) (fault : DerFailure)
    (rb ra rs xb xa xs : Memory) (vr : Btcd.RiscV.State) (vx : X86.State) (ok : Bool) : Prop where
  /-- The linked RV64 parser and handler propagate the classified error. -/
  rvPath : RV64.EngineWitness.WithWitness.DerExecution mr flags i signature method rf p a c
    fault rb ra rs vr
  /-- The linked x86-64 parser and handler propagate the same error. -/
  xPath : X86.EngineWitness.WithWitness.DerExecution mx flags i signature method xf q b d
    fault xb xa xs vx
  /-- The RV64 caller observes the original interface and the actual boxed fields. -/
  rvReturn : RV64.EngineWitness.WithWitness.DerObserved mr fault vr ok
  /-- The x86-64 caller observes the same code and its own boxed message. -/
  xReturn : X86.EngineWitness.WithWitness.DerObserved mx fault vx ok

/-- A failed encoding test on a nonempty signature identifies one fault
using only the original bytes, before either service chooses its scratch. -/
theorem classified_of_malformed (ne : signature.data ≠ [])
    (malformed : Der.isStrict signature.data.dropLast = false) :
    ∃ fault, DerFailure.classify signature.data = some fault := by
  cases choice : DerFailure.classify signature.data with
  | none =>
    have strict := (DerFailure.classify_none_iff_strict ne).mp choice
    rw [malformed] at strict
    contradiction
  | some fault => exact ⟨fault, rfl⟩

/-- Both public returns come from the methods reached by the original two
constructor runs and the indicated six independent scratch values. -/
theorem LengthReached.rejectDer
    (length : LengthReached mr mx flags body i signature method p q a b c d)
    (enc : EncodingReached mr mx flags body i signature key p q method a b)
    (parser : ParserReached mr mx flags body i signature key t v p q)
    (calls : VerifierReached mr mx flags body i sig signature key rf xf t v)
    (check : CheckReached mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (bad : DerFailure.classify signature.data = some fault)
    (rb ra rs xb xa xs : Memory) :
    ∃ vr vx, DerTerminal mr mx flags i signature method rf xf p q a b c d fault
      rb ra rs xb xa xs vr vx false := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ri := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  have xi := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).1
  obtain ⟨rd, xd⟩ := run.digestImages
  obtain ⟨vr, rvPath, rvReturn⟩ :=
    check.rvPath.der_execute calls.rvCall parser.rvCall enc.rvCall length.rvPath length.enabled
      bad ri rd rb ra rs
  obtain ⟨vx, xPath, xReturn⟩ :=
    check.xPath.der_execute calls.xCall parser.xCall enc.xCall length.xPath length.enabled
      bad xi xd xb xa xs
  exact ⟨vr, vx, rvPath, xPath, rvReturn, xReturn⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
