import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullEncodingSite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReturned
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerCopied

/-!
  # The two RV64 CHECKSIG return values for an empty signature

  The checker returns false. The helper then reports successful opcode
  execution, with false in the caller's Boolean slot. The two values
  belong to different machine states.

  Checked claims:
  * The helper returns false in the result slot and changes no other
    byte outside its private stack area.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

/-- The checker either returns directly or first copies the measured
key through its linked stub and the existing copy response. -/
def NullCheckerPath (w u : State) : Prop :=
  Returns permissions w (· = u) ∨
    ∃ a b address n, SignatureHeader w.mem (w.regs 12) address n ∧
      CheckedTrace permissions w a ∧ a.pc = coreRV64MemcpyPLTBase ∧
      KeyTransfer address n a b ∧ Returns permissions b (· = u)

/-- The signature helper performs two empty suffix moves, the finite
deletion scan and the checker call, retaining the exact service links. -/
def NullSigPath (t u : State) : Prop :=
  ∃ done w, NullDeletePath t done ∧ CheckedTrace permissions done w ∧
    w.pc = coreRV64CheckECDSASignatureBase ∧ w.regs 1 = coreRV64EvalCheckSigBase + 530 ∧
    w.regs 11 = t.regs 10 ∧ w.regs 12 = t.regs 11 ∧ w.regs 9 = t.regs 15 ∧
    NullCheckerPath w u

/-- An actual linked checker rejection reaches the CHECKSIG continuation
with the result byte cleared and all other caller reads intact. -/
structure NullSigResult (t u v : State) : Prop where
  /-- Checked execution reaches the checker return site. -/
  trace : NullSigPath t u
  /-- The checked link resumes the signature helper. -/
  pc : u.pc = coreRV64EvalCheckSigBase + 530
  /-- The checker rejected this empty signature. -/
  value : u.regs 10 = 0
  /-- Earlier writes stay in the helper's frames below the interpreter. -/
  frame : Framed t.mem u.mem deleteScratch 576
  /-- The linked return publishes the decision and restores the interpreter. -/
  helper : HelperReturned false t u v

/-- The caller receives a zero decision byte and retains every other
read outside the nested helper frames. -/
theorem NullSigResult.published (h : NullSigResult t u v) :
    readLE v.mem (child sp + 202) 1 = 0 ∧
    ∀ a k, DisjointRead deleteScratch 576 a k → DisjointRead (child sp + 202) 1 a k →
      readLE v.mem a k = readLE t.mem a k := by
  refine ⟨h.helper.resultByte, ?_⟩
  intro a k gap free
  rw [h.helper.mem, decisionMemory, DisjointRead.read_store free]
  exact h.frame a k gap

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
