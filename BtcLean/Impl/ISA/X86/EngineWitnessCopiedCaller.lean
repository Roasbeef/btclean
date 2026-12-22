import BtcLean.Impl.ISA.X86.EngineWitnessVerifierConstructed
import BtcLean.Impl.ISA.X86.ExecuteObjectMove

/-!
  # The original CHECKSIG caller on x86-64

  Checked claims:
  * The two pops keep the dispatch link and save the caller's frame pointer.
  * The returned interface accompanies the original engine and length.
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

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q : State}

/-- The bottom of the 288-byte CHECKSIG result area is also the
stack pointer at each constructor continuation. -/
def resultSP : Word := checkFrame + 296

/-- The saved frame pointer and the CHECKSIG link survive both linked pops. -/
theorem CheckSigPopped.links (pops : CheckSigPopped m sig signature key s t)
    (call : CheckSigCall m sig h signature key z s) :
    readLE t.mem (checkFrame + 1344) 8 = s.regs 5 ∧
    readLE t.mem (checkFrame + 1352) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
  obtain ⟨⟨_, _, _, _, _, _, c⟩, _, link, _⟩ := call
  have top : s.regs 4 = checkFrame + 1352 := c.top
  rw [top] at link
  obtain ⟨_, _, _, _, _, saved, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := pops.path
  rw [mem, saved]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [nippedWith, beforeSignature, savePublicKey, checkSaved, DisjointRead.read_store,
      readLE_store64, link, and_self]

/-- The original VM, dispatcher's saved BP and link, and the signature
length reloaded by the handler are present at constructor entry. -/
theorem BaseVerifier.savedCallerWith
    (verifier : ∃ t, CheckSigPopped m sig signature key s t ∧
      BaseCall permissions checkFrame (window 0) t v)
    (call : CheckSigCall m sig h signature key z s) :
    readLE v.mem (checkFrame + 1392) 8 = window 0 ∧
    readLE v.mem (checkFrame + 648) 8 = word signature.data.length ∧
    readLE v.mem (checkFrame + 1344) 8 = s.regs 5 ∧
    readLE v.mem (checkFrame + 1352) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
  obtain ⟨t, pops, check⟩ := verifier
  obtain ⟨heap, kept, mem⟩ := check.memory
  obtain ⟨bp, link⟩ := pops.links call
  unfold Framed at kept
  have orig := pops.empty.1
  have len := pops.signatureWords.2.1
  rw [mem]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [DisjointRead.read_store, kept, saveSignature, readLE_store64,
      orig, bp, link, len, and_self]

/-- The clear-flag verifier path supplies the same saved words. -/
theorem BaseVerifier.savedCaller (base : BaseVerifier m i sig h signature key s v)
    (call : CheckSigCall m sig h signature key z s) :
    readLE v.mem (checkFrame + 1392) 8 = window 0 ∧
    readLE v.mem (checkFrame + 648) 8 = word signature.data.length ∧
    readLE v.mem (checkFrame + 1344) 8 = s.regs 5 ∧
    readLE v.mem (checkFrame + 1352) 8 = btcdAMD64DispatchOpcodeBase + 2543 :=
  BaseVerifier.savedCallerWith base.path call

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
