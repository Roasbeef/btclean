import RattlePublicError

/-!
  # The classified branch of the physical checker

  The consensus flag and classifier determine the branch. In every
  completion the processor reaches the corresponding conversion call.
  After the Rattle return to the parser, btclean's linked x86 semantics
  carry the error to Execute's caller.

  Checked claims:
  * The nonempty classified signature fails the DERSIG check.
  * The reached conversion and the public rejection use that exact fault.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open _root_.X86.Decode (Dialect)
open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Script (Token)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i count : Nat} {signature key : Token} {method : UInt8}
  {m left right : Memory} {flags : BtcLean.Script.Flags}
  {a s t u start done : State} {sig hash pk : List UInt8}
  {fault : DerFailure}

/-- A classified nonempty signature fails the strict check on its prefix
and returns the DER error under DERSIG. -/
theorem classified_der (ne : sig ≠ []) (on : flags.derSig = true)
    (classified : DerFailure.classify sig = some fault) :
    BtcLean.Secp256k1.Der.isStrict sig.dropLast = false ∧
      checkSignatureEncoding flags sig = .error .sigDer := by
  have fails : BtcLean.Secp256k1.Der.isStrict sig.dropLast = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    have ok := (DerFailure.classify_none_iff_strict ne).mpr pass
    rw [classified] at ok
    contradiction
  exact ⟨fails, by simp [Spend.keyHash_encoding flags ne, on, fails]⟩

/-- The linked checker reaches the classified fault and every physical
request at that call carries its response through the public return. -/
def PublicEncoding (m : Memory) (flags : BtcLean.Script.Flags) (i : Nat)
    (signature key : Token) (method : UInt8) (a t u : State) (fault : DerFailure)
    (verdict : Bool) : Prop :=
  DerFailure.classify signature.data = some fault ∧
    checkSignatureEncoding flags signature.data = .error .sigDer ∧
    ∃ n c, CheckedTrace permissions u c ∧ EncodingBoundary m flags i signature key method t u n c ∧
      ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
      ∀ f : _root_.X86.Flags,
        let initial := entryRegs u f
        RamRun bias (fun ram q =>
          Realizes false bias initial c ram q ∧
            ∃ z, DerErrorEntry u z fault ∧ DerBoxCall fault z c ∧
              PublicErrorResponse m signature a t u z c fault verdict d bias initial ram q)
          (ramImage bias u.mem) (cycles d.cpu n initial)

/-- Under DERSIG, a classified signature forces the error branch in
every processor run and every linked continuation rejects it. -/
theorem ServedEncoding.execute
    (served : ServedEncoding m flags i signature key method t u)
    (check : ReachedCheckSig m sig hash signature key start done left right a)
    (verifier : VerifierCall m flags i sig signature key a s)
    (parser : ParserCall m flags i signature key s t)
    (entry : EncodingRequest m flags i signature key t u method)
    (images : RV64.EngineWitness.Segment.Installed m
      (Spend.SplitFixture.parts i count sig pk verifierSegments))
    (digest : RV64.EngineWitness.Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig pk))
    (on : flags.derSig = true) (classified : DerFailure.classify signature.data = some fault) :
    PublicEncoding m flags i signature key method a t u fault false := by
  have ne := List.ne_nil_of_length_pos entry.sigBytes.2.2.2.1
  have bad := (classified_der ne on classified).2
  obtain ⟨n, c, trace, boundary, run⟩ := served
  refine ⟨classified, bad, n, c, trace, boundary, ?_⟩
  intro d bias dial page f
  apply (run dial page f).mono
  rintro ram q ⟨realized, (⟨ok, _⟩ | ⟨_, z, actual, err, box, choice, response⟩)⟩
  · rw [bad] at ok
    contradiction
  cases Option.some.inj (choice.symm.trans classified)
  exact ⟨realized, z, err, box, response.execute check verifier parser entry images digest⟩

#assert_axioms classified_der
#assert_axioms ServedEncoding.execute

end BtcLean.Impl.ISA.X86.Rattle
