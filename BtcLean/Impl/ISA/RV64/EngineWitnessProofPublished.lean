import BtcLean.Impl.ISA.RV64.EngineWitnessProofLifetime

/-!
  # RV64 CHECKSIG publishes either actual verdict

  Checked claims:
  * Only a positive measured result invokes the one-byte allocator.
  * Every allocator scratch yields the same step and retained caller.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

variable {result : State} {count : Nat} {verdict : Bool}

/-- Only the true arm needs an additional object. It returns from
the one-byte allocation and executes the checked byte store. -/
def ProofSource (signature : Script.Token) (verdict : Bool) (scratch : Memory)
    (a y e : State) (bits : Word := 0) : Prop :=
  if verdict then
    ∃ u v, TrueRequest signature y u ∧ TrueGrant scratch u v ∧ TrueReady a v e bits ∧
      Allocated permissions occupied checkSigSP acceptedPtr 1 ∧
      Keeps (fun x => occupied x ∧ issueScratch ≤ (x - 0x7000).toNat) y.mem e.mem
  else e = y

/-- The actual decision reaches the depth check with one stack item
under every independent choice of private allocator scratch. -/
theorem ProofHandler.publishWith {init : Nat → Word} {bits : Word}
    (entered : ProofHandler a y signature verdict bits)
    (mask : (bits &&& 512) = 0)
    (call : CheckSigCallFrom m init sig h signature key s a) (code : CheckSigCode a.mem)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) (scratch : Memory) :
    ∃ e f result, ProofSource signature verdict scratch a y e bits ∧
      ProofStep m i sig h verdict a e f result init bits := by
  have env := (DigestLayout.setupIn ok).1.after call.2.1.2.2.kept
  cases verdict with
  | false =>
    obtain ⟨f, stored⟩ := entered.negativeWith mask code env
    obtain ⟨result, step⟩ :=
      SigPlaced.stepWith (verdict := false) stored entered.outer (by simp) call ok size
    exact ⟨y, f, result, rfl, step⟩
  | true =>
    have methods := (equalCodeIn ok).after call.2.1.2.2.kept
    obtain ⟨u, request⟩ := entered.requestWith code methods
    obtain ⟨v, grant⟩ := request.grant scratch
    obtain ⟨e, ready⟩ := grant.readyWith request entered code
    obtain ⟨f, stored⟩ := ready.placeWith code env
    obtain ⟨result, step⟩ :=
      SigPlaced.stepWith (verdict := true) stored ready.outer (fun _ => ready.one) call ok size
    exact ⟨e, f, result, ⟨u, v, request, grant, ready, grant.exclusive,
      ready.heldWith grant request⟩, step⟩

/-- The original clear-flag caller reaches the depth check for either result. -/
theorem ProofHandler.publish (entered : ProofHandler a y signature verdict)
    (call : CheckSigCall m i sig h signature key s a) (code : CheckSigCode a.mem)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) (scratch : Memory) :
    ∃ e f result, ProofSource signature verdict scratch a y e ∧
      ProofStep m i sig h verdict a e f result :=
  entered.publishWith (by decide) call code ok size scratch

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
