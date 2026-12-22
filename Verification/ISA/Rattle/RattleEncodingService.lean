import RattleBoxPhysical
import RattleClassifiedRequest

/-!
  # The encoding check on both sides of the external conversion

  Start once at the actual parser call. Every processor completion
  returns nil to the parser or enters the service. For each service
  request, the responder operates on that very RAM and register file.
  Its reply starts the remaining instructions on the same processor.

  Checked claims:
  * The reached request carries the fault selected by the independent
    classifier on the actual measured signature bytes.
  * The exact saved frame returns with the selected boxed error for
    every private scratch image and choice of response flags.
  * The two processor segments are separated only by the explicit
    conversion model. The runtime's own instructions are outside them.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

open BtcLean.Impl.ISA.Spend (PushSequence)
open BtcLean.Impl.ISA.RV64.EngineWitness (live old window separate outside)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}
  {a u v : State}

open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.Execute (derOffset)

open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Execute (derLink)
open BtcLean.Impl.ISA.Spend.DerFailure (localError)

variable {fault : DerFailure} {z c : State}

variable {scratch : Memory} {back y : State}

open BtcLean.Impl.ISA.RV64.EngineWitness (copyError)
open BtcLean.Impl.ISA.Spend.DerFailure (effect arguments)
open BtcLean.Impl.ISA.X86.EngineWitness (resume)

variable {bias : Nat} {ram : Contents} {initial q : Regs}

open _root_.X86.Decode (Dialect)

/-- The return to the parser follows the existing external service
and its checked reply. Every epilogue completion realizes the same
error pair and heap words. -/
def ErrorResponse (u z c : State) (fault : DerFailure) (d : Dialect)
    (bias : Nat) (initial : Regs) (ram : Contents) (q : Regs) : Prop :=
  ObservedBox fault bias ram q ∧
    ∀ scratch, ∃ back y, DerReturned fault scratch u z c back y ∧
      ∀ f : _root_.X86.Flags,
        RamRun bias (fun out r =>
          Realizes false bias initial y out r ∧ ObservedError u fault bias out r)
          (replyRam bias ram q scratch) (cycles d.cpu (errorExitCycles fault)
            (replyRegs bias ram q f))

/-- Every realization of the CALL, with its actual registers and RAM,
can resume through the checked RET after the explicit response. -/
theorem error_response {d : Dialect}
    (entry : EncodingRequest m flags i signature key t u method)
    (drop : Execute.DropImages permissions live old m) (route : RouteCode m)
    (error : DerErrorEntry u z fault) (call : DerBoxCall fault z c)
    (dial : Tested d) (page : bias % pageBytes = 0)
    (reached : Realizes false bias initial c ram q) :
    ErrorResponse u z c fault d bias initial ram q := by
  refine ⟨observe_box call reached, ?_⟩
  intro scratch
  obtain ⟨back, reply⟩ := call.reply error entry drop route scratch
  obtain ⟨_, count, y, _, run, eq, result⟩ := btcd_error_return entry error reply
  subst count
  refine ⟨back, y, result, ?_⟩
  intro f
  exact (run dial page (realize_reply reply reached f)).mono fun _ _ realized =>
    ⟨realized, observe_error result realized⟩

/-- Every result of the initial processor run either exposes a nil
return or carries the whole response and post-conversion processor
run from that exact physical request for the independently classified fault. -/
def ServedEncoding (m : Memory) (flags : BtcLean.Script.Flags) (i : Nat)
    (signature key : BtcLean.Script.Token) (method : UInt8) (t u : State) : Prop :=
  ∃ n c, CheckedTrace permissions u c ∧ EncodingBoundary m flags i signature key method t u n c ∧
    ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      let initial := entryRegs u f
      RamRun bias (fun ram q =>
        Realizes false bias initial c ram q ∧
          ((checkSignatureEncoding flags signature.data = .ok () ∧
              ObservedParser u flags signature.data bias ram q) ∨
            (checkSignatureEncoding flags signature.data = .error .sigDer ∧
              ∃ z fault, DerErrorEntry u z fault ∧ DerBoxCall fault z c ∧
                DerFailure.classify signature.data = some fault ∧
                ErrorResponse u z c fault d bias initial ram q)))
        (ramImage bias u.mem) (cycles d.cpu n initial)

/-- The caller reaches the original success return or the converted
failure return using the existing conversion contract. The checked
encoding decision determines the branch without a verdict premise. -/
theorem btcd_encoding_service
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key])
    (drop : Execute.DropImages permissions live old m) (route : RouteCode m) :
    ServedEncoding m flags i signature key method t u := by
  obtain ⟨n, c, trace, ⟨boundary, selected⟩, physical⟩ :=
    btcd_classified_request entry parser verifier seq
  refine ⟨n, c, trace, boundary, ?_⟩
  intro d bias dial page f
  apply (physical dial page f).1.mono
  intro ram q reached
  refine ⟨reached, ?_⟩
  obtain ⟨_, z, checked, (⟨ok, rfl, _⟩ | ⟨bad, _, fault, error, call⟩)⟩ := boundary
  · exact .inl ⟨ok, checked.observe reached⟩
  exact .inr ⟨bad, z, fault, error, call, selected bad call,
    error_response entry drop route error call dial page reached⟩

#assert_axioms error_response
#assert_axioms btcd_encoding_service

end BtcLean.Impl.ISA.X86.Rattle
