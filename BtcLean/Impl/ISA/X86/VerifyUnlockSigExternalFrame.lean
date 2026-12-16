import BtcLean.Impl.ISA.X86.VerifyUnlockSigGrew
import BtcLean.Impl.ISA.X86.VerifyUnlockSigInlineReach
import BtcLean.Impl.ISA.X86.EvalSignatureExternal

/-!
  # Reads outside the signature allocation

    The signature reservation lies beyond the original headers, payloads
  and caller memory. Its upper bound is used only for separation. The
  actual accesses still require permission for the measured allocation.

  Checked claims:
  * Body reads preserve the loaded source and the caller.
  * The same reads preserve both original live stack items.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

variable {heap : Memory}

/-- A range in the original low storage cannot intersect even the
largest signature allocation. -/
theorem outsideSignature {keep : Word → Prop} {a : Word}
    (low : ∀ p, keep p → p.toNat < signatureBuffer.toNat)
    (span : Span keep a n) : DisjointRead signatureBuffer 784 a n :=
  (Core.SequencePool.signatureFresh (total := 523) access (by decide) (by decide) low).apart span

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The three write regions preserve the protected script, loader and
both enclosing call frames. -/
theorem BodyReads.inputs (reads : BodyReads m heap) (source : Source hash m) :
    Source hash heap ∧ (Caller m → Caller heap) := by
  have low : ∀ a, live a → a.toNat < signatureBuffer.toNat :=
    fun a ha => (lower a ha).trans (by decide)
  exact ⟨source.after fun a n ext => reads a n
    (ext.2.storeField 3728 80 (by decide)) (ext.2.storeField 3960 32 (by decide))
    (outsideSignature low ext.1.1), fun caller => caller.after fun a n span gap _ _ _ =>
      reads a n (gap.storeField 3728 80 (by decide)) (gap.storeField 3960 32 (by decide))
        (outsideSignature low span)⟩

omit supplied in
/-- The two input items and their four-slot allocation are disjoint
from all three write regions and keep their exact contents. -/
theorem BodyReads.stack (reads : BodyReads m heap)
    (earlier : Earlier live [(ptr, signature), (address, key)]) (slots : array = headers 4)
    (h : MainStack permissions live m sp array 4 [(ptr, signature), (address, key)]) :
    MainStack permissions live heap sp array 4 [(ptr, signature), (address, key)] := by
  subst array
  refine ⟨h.nonempty, h.fits, h.header.after ?_, h.storage.1.after
    (Core.StackItems.headersOfReads ?_) (h.storage.2.1.protectedReads ?_), h.storage.2⟩
  · intro i hi
    exact reads _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (insertSP - 8) 80 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead pushObject 32 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead signatureBuffer 784 (sp + 1984#64) 24).field i _ hi)
  · intro i j bound
    have fits := bound.trans (Nat.mul_le_mul_left 24 h.fits)
    exact reads _ _ ((h.apart (held (by decide))).field i j fits)
      ((h.apart (held (by decide))).field i j fits)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead signatureBuffer 784 (headers 4) 96).field i j fits)
  intro a k span away
  exact reads a k (away _ _ (held (by decide))) (away _ _ (held (by decide)))
    (outsideSignature (fun p hp => (earlier p hp).trans
      (by simp only [List.length_cons, List.length_nil]; decide)) span)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
