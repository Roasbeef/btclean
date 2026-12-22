import RattleEncodingServiceSelected
import BtcLean.Impl.ISA.X86.EngineWitnessDerPropagation

/-!
  # From the x86 encoding return to btcd's public error

  Rattle runs the encoding epilogue after the conversion service.
  The linked btclean proof starts the parser at that same return state.
  The later allocation and type assignment use their existing services.

  Checked claims:
  * The parser sees the same interface and three error words that
    Execute returns to its caller.
  * Every conversion, allocation and assignment response preserves
    the rejection through the checked continuation.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open _root_.X86.Decode (Dialect)
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script (Token)
open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i count : Nat} {signature key : Token} {method : UInt8}
  {m left right : Memory} {flags : BtcLean.Script.Flags}
  {a s t u z c start done : State} {sig hash pk : List UInt8}
  {fault : DerFailure} {d : Dialect} {bias : Nat} {initial q : Regs} {ram : Contents}

/-- The encoding return in physical RAM and Execute's public return
agree on the two result registers and the three words of the boxed error. -/
def SameError (bias : Nat) (out : Contents) (r : Regs) (final : State) : Prop :=
  r.gpr.get .rax = final.regs 0 ∧ r.gpr.get .rbx = final.regs 3 ∧
    ramWord bias out (r.gpr.get .rbx) = readLE final.mem (final.regs 3) 8 ∧
    ramWord bias out (r.gpr.get .rbx + 8) = readLE final.mem (final.regs 3 + 8) 8 ∧
    ramWord bias out (r.gpr.get .rbx + 16) = readLE final.mem (final.regs 3 + 16) 8

/-- The physical return and the public observation of the same fault
agree on the interface, error code, message address and length. -/
theorem ObservedError.sameError {final : State} {verdict : Bool}
    (physical : ObservedError u fault bias ram q)
    (caller : DerObserved m fault final verdict) :
    SameError bias ram q final := by
  obtain ⟨_, _, _, _, tag, ptr, code, msg, len⟩ := physical
  obtain ⟨num, addr, size⟩ := caller.fields
  exact ⟨tag.trans caller.pair.1.symm, ptr.trans caller.pair.2.symm,
    code.trans num.symm, msg.trans addr.symm, len.trans size.symm⟩

/-- Each conversion reply supplies a common parser return for the Rattle
epilogue and the linked continuation. For every later service response,
every processor completion agrees with that same public result. -/
def PublicErrorResponse (m : Memory) (signature : Token) (a t u z c : State)
    (fault : DerFailure) (verdict : Bool) (d : Dialect) (bias : Nat)
    (initial : Regs) (ram : Contents) (q : Regs) : Prop :=
  ObservedBox fault bias ram q ∧
    ∀ box, ∃ back y, DerReturned fault box u z c back y ∧
      ∀ allocation assignment, ∃ final,
        DerPropagation m fault signature a t y allocation assignment final ∧
        DerObserved m fault final verdict ∧
        ∀ f : _root_.X86.Flags,
          RamRun bias (fun out r =>
            Realizes false bias initial y out r ∧ ObservedError u fault bias out r ∧
              SameError bias out r final)
            (replyRam bias ram q box) (cycles d.cpu (errorExitCycles fault)
              (replyRegs bias ram q f))

/-- The exact encoding return reached from a physical service request
extends through the checked parser and Execute to a public rejection. -/
theorem ErrorResponse.execute (response : ErrorResponse u z c fault d bias initial ram q)
    (check : ReachedCheckSig m sig hash signature key start done left right a)
    (verifier : VerifierCall m flags i sig signature key a s)
    (parser : ParserCall m flags i signature key s t)
    (entry : EncodingRequest m flags i signature key t u method)
    (images : RV64.EngineWitness.Segment.Installed m
      (Spend.SplitFixture.parts i count sig pk verifierSegments))
    (digest : RV64.EngineWitness.Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig pk)) :
    PublicErrorResponse m signature a t u z c fault false d bias initial ram q := by
  refine ⟨response.1, ?_⟩
  intro box
  obtain ⟨back, y, returned, run⟩ := response.2 box
  refine ⟨back, y, returned, ?_⟩
  intro allocation assignment
  obtain ⟨final, after⟩ :=
    returned.execute check verifier parser entry images digest allocation assignment
  refine ⟨final, after, after.observed, ?_⟩
  intro f
  exact (run f).mono fun _ _ pair => ⟨pair.1, pair.2, pair.2.sameError after.observed⟩

#assert_axioms ObservedError.sameError
#assert_axioms ErrorResponse.execute

end BtcLean.Impl.ISA.X86.Rattle
