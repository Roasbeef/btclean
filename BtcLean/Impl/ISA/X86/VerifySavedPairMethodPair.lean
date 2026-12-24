import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResources
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerPair

/-!
  # Releasing the public key before the signature

  Both input slots are still live after the helper returns.
  The first deletion publishes the shortened bound and resumes
  the interpreter. The second leaves the full array empty.

  Checked claims:
  * The measured key allocation is released first at +13778.
  * The signature release restores the stack at +13830.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

open Eval.InlineInsert
variable {ip prev invoke : State}

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}

/-- The successful helper proceeds to the exact public key deletion
and resumes the original interpreter at +13778. -/
theorem MethodExit.popKey
    (h : MethodExit flags hash signature key ptr address array origin target u done)
    (size : hash.length = 20) :
    ∃ first, InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778)
      key.length 3 first := by
  obtain ⟨image, del⟩ := h.source.inputCode size
  obtain ⟨top, tls, df, bp, script⟩ := h.frame
  have item : Core.Output.Holds done.mem (array + 24) address (address + word key.length) key :=
    h.stack.storage.1 1 (by simp)
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13704 74
  have fetch := region_span ex (by decide +kernel : 13704 + 74 ≤ coreAMD64EvalScript.size)
  rw [← key_eq] at text fetch
  have run := Eval.Checker.popKey (f := done.flags) (fs := done.fsBase) text fetch rfl
    top bp (by rw [h.result.1]; rfl) h.main h.stack.header item.1 h.resources.1.1.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    h.stack.storage.2.2.1.2.1 (h.stack.apart (held (by decide)))
    (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13704#64 + 0 = done.pc from h.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact releaseInput path edge (by decide) (by decide) df script tls del

/-- The shortened main stack supplies the signature allocation
to the second delete, leaving the four-slot array empty. -/
theorem MethodExit.popSignature
    (h : MethodExit flags hash signature key ptr address array origin target u done)
    (size : hash.length = 20)
    (one : InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778)
      key.length 3 first) :
    ∃ second, InputRelease first array ptr (coreAMD64EvalScriptBase + 13830)
      signature.length 14 second := by
  obtain ⟨image, del⟩ := (h.source.after one.reads.1).inputCode size
  have main := popStack (items := [(ptr, signature)]) (ptr := address) (bytes := key)
    h.stack (by simp) one.mem
  have item : Core.Output.Holds first.mem array ptr (ptr + word signature.length) signature := by
    simpa using main.storage.1 0 (by simp)
  have arg := (one.reads.2 160 8 (by decide)).trans h.main
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13778 52
  have fetch := region_span ex (by decide +kernel : 13778 + 52 ≤ coreAMD64EvalScript.size)
  rw [← signature_eq] at text fetch
  have run := Eval.Checker.popSignature (f := first.flags) (fs := first.fsBase) text fetch rfl
    one.regs.1 one.regs.2.1 one.stack arg main.header item.1 h.resources.2.1.1.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    main.storage.2.2.1.2.1 (main.apart (held (by decide))) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13778#64 + 0 = first.pc from one.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact releaseInput path edge (by decide) (by decide) one.direction one.regs.2.2 one.tls del

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
