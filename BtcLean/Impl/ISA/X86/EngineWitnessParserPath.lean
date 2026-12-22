import BtcLean.Impl.ISA.X86.ExecuteBasePath
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierTransaction

/-!
  # The x86-64 verifier's three live return links

  Checked claims:
  * parseBaseSigAndPubkey enters with links for both parser callers
    and the original CHECKSIG handler in the same stack.
  * The saved frame pointers and both pointer spills agree with the
    registers before each call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The byte parser's entry SP, at the bottom of the two call frames. -/
def parserFrame : Word := checkFrame - 192

/-- Both linked parser calls share the constructor's frame. -/
def ParserPath (v out : State) : Prop :=
  (∃ t, BaseParserCall permissions parserFrame v t ∧
    ValueParserCall permissions parserFrame t out) ∧
  ParserArgs v out ∧ Framed v.mem out.mem parserFrame 808

/-- The concrete guard, all arguments and both called images follow
from the same selected input that reached the constructor. -/
theorem CheckSigPopped.invokeParser (popped : CheckSigPopped m sig signature key s t)
    (base : BaseCall permissions checkFrame (window 0) t v) (loaded : CheckSigCode v.mem)
    (other : Loaded live old v.mem btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier
      (UserSpan permissions.executable btcdAMD64ParseBaseSigVerifierBase
        btcdAMD64ParseBaseSigVerifier.size)) :
    ∃ out, ParserPath v out := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, g, _⟩ := popped.path
  have thread := base.frame.2.2.1.trans g
  have code := loaded.base
  obtain ⟨t, u, first, next, args, frame⟩ :=
    enterValueParser (sp := parserFrame) code.1 code.2.1 other.1 other.2.1
      (writable (by decide) (by decide)) (by rw [thread]; exact readable (by decide))
      (by rw [thread]; exact separate (by decide) (by decide) (by decide))
      (by rw [thread, loaded.guard]; decide)
      (by rw [thread, loaded.guard]; decide)
      base.pc base.frame.1 base.frame.2.2.2.2.1 base.frame.2.2.2.2.2
  exact ⟨u, ⟨t, first, next⟩, args, frame⟩

/-- The original verifier context supplies both executable images and the guard. -/
theorem VerifierContext.invoke {body : TxBody}
    (ctx : VerifierContext m body i sig h signature key s v) :
    ∃ out, ParserPath v out := by
  obtain ⟨_, popped, base⟩ := ctx.call.path
  exact popped.invokeParser base ctx.call.loaded (ctx.code 4 rfl)

/-- The exact two new link words and the CHECKSIG link are all
available at entry to the key and signature parser. -/
theorem ParserPath.links (route : ParserPath v out)
    (link : readLE v.mem (checkFrame + 288) 8 = btcdAMD64OpcodeCheckSigBase + 2010) :
    readLE out.mem parserFrame 8 = btcdAMD64ParseBaseSigVerifierBase + 118 ∧
    readLE out.mem (parserFrame + 64) 8 = parserFrame + 472 ∧
    readLE out.mem (parserFrame + 72) 8 = btcdAMD64NewBaseSigVerifierBase + 143 ∧
    readLE out.mem (parserFrame + 472) 8 = v.regs 5 ∧
    readLE out.mem (parserFrame + 480) 8 = btcdAMD64OpcodeCheckSigBase + 2010 ∧
    readLE out.mem (parserFrame + 776) 8 = v.regs 0 ∧
    readLE out.mem (parserFrame + 800) 8 = v.regs 7 := by
  obtain ⟨t, ⟨_, _, _, bp, _, first, tmp, clear, empty, eq⟩,
    _, _, _, _, _, heap, area, mem⟩ := route.1
  unfold Framed at area empty clear
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [mem, DisjointRead.read_store, Scan.read_eight, true_and, and_true,
      area, parserSaved, eq, empty, clear, baseSaved, bp]
  exact link

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
