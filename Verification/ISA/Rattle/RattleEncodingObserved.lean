import RattleEncodingLength

/-!
  # Observing the caller's encoding result from physical RAM

  The caller state retains its actual flags in the small machine.
  The processor may start with arbitrary arithmetic flags because
  CMP is the first instruction. The direction bit follows the caller.

  Checked claims:
  * The reached caller states have traces and concrete processor runs.
  * Every processor outcome exposes the same return or constructor,
    the same live stack words and the same resulting memory.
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

/-- The original checked trace and an execution independent of incoming
arithmetic flags yield a segment from the actual caller state. -/
theorem Segment.withCaller {post : Nat → State → Prop}
    (start : Segment p { s with flags := .unknown } post)
    (original : ∀ k t, post k t → CheckedTrace p s t) :
    Segment p s post ∧ ConcreteSegment p s post := by
  obtain ⟨user, k, t, _, run, ok⟩ := start
  have trace := original k t ok
  constructor
  · refine ⟨user, k, t, trace, ?_, ok⟩
    intro d bias initial r ram dial page realized
    obtain ⟨back, keep, quiet, rip, gpr, _, tls⟩ := realized
    exact run dial page ⟨back, keep, quiet, rip, gpr, unknown_flags _, tls⟩
  refine ⟨k, t, trace, ok, ?_⟩
  intro d bias dial page initial
  have fresh := realizes_entry (tls := false) { s with flags := .unknown } bias initial
    rfl user (by intro h; contradiction)
  have actual := run dial page fresh
  exact ⟨actual, actual.result⟩

/-- Starting at the actual method call, both processors have a concrete
outcome and every outcome realizes the same linked Script decision. -/
theorem btcd_parser_encoding
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) :
    Segment permissions u (ParserEncoding u flags signature.data method) ∧
      ConcreteSegment permissions u (ParserEncoding u flags signature.data method) :=
  (parser_encoding entry parser verifier seq).withCaller fun _ _ h => h.2.1

/-- The eleven- or fourteen-cycle checkpoint realizes the existing
SignatureLength witness from the actual caller's state. -/
theorem btcd_parser_length
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) (on : flags.derSig = true) :
    ConcreteSegment permissions u (fun k v =>
      k = (if signature.data.dropLast.length < 8 then 11 else 14) ∧
      SignatureLength m flags i signature method t u v) :=
  ((parser_signature_length entry parser verifier seq on).withCaller
    fun _ _ h => h.2.trace).2

/-- RAM contains the original image with only two frame spills. RIP
and the low GPRs expose the parser return with a nil interface, or the
DER constructor with its live caller's frame. -/
def ObservedParser (u : State) (flags : BtcLean.Script.Flags) (sig : List UInt8)
    (bias : Nat) (out : Contents) (r : Regs) : Prop :=
  Backs bias out (encodingWrites u.mem valueFrame u.regs) ∧
  r.gpr.get .r14 = u.regs 14 ∧
  ((checkSignatureEncoding flags sig = .ok () ∧
     r.rip = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧ r.gpr.get .rsp = valueFrame + 56 ∧
     r.gpr.get .rbp = u.regs 5 ∧ r.gpr.get .rax = 0 ∧ r.gpr.get .rbx = 0) ∨
   (checkSignatureEncoding flags sig = .error .sigDer ∧ encodingErrorPC r.rip ∧
     r.gpr.get .rsp = valueFrame ∧ r.gpr.get .rbp = valueFrame + 40 ∧
     r.gpr.get .rax = u.regs 0 ∧ r.gpr.get .rbx = u.regs 3 ∧
     r.gpr.get .rdx = Spend.btcdFlagArgument flags))

/-- Every physical realization of the reached state has the corresponding
RIP, frame, returned error words or constructor inputs and RAM. -/
theorem ParserEncoding.observe {bias k : Nat} {initial r : Regs} {out : Contents}
    (h : ParserEncoding u flags sig method k v) (done : Realizes false bias initial v out r) :
    ObservedParser u flags sig bias out r := by
  obtain ⟨back, _, _, rip, regs, _⟩ := done
  obtain ⟨_, _, stop, caller, _⟩ := h
  rcases stop with ⟨ok, _, _, rsp, bp, g, _, _, _, ax, bx, heap⟩ |
      ⟨err, dest, heap, _, rsp, bp, g, _, _, ax, bx, dx⟩
  · exact ⟨heap ▸ back, (regs .r14 (by decide)).trans g, .inl ⟨ok, rip.trans (caller ok).1,
      (regs .rsp (by decide)).trans rsp, (regs .rbp (by decide)).trans bp,
      (regs .rax (by decide)).trans ax, (regs .rbx (by decide)).trans bx⟩⟩
  exact ⟨heap ▸ back, (regs .r14 (by decide)).trans g, .inr ⟨err, rip.symm ▸ dest,
    (regs .rsp (by decide)).trans rsp, (regs .rbp (by decide)).trans bp,
    (regs .rax (by decide)).trans ax, (regs .rbx (by decide)).trans bx,
    (regs .rdx (by decide)).trans dx⟩⟩

#assert_axioms Segment.withCaller
#assert_axioms btcd_parser_encoding
#assert_axioms btcd_parser_length
#assert_axioms ParserEncoding.observe

end BtcLean.Impl.ISA.X86.Rattle
