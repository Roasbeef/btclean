import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerRelease

/-!
  # Readback across a CHECKSIG input release

  The two scalar writes exclude the interpreter frame and every
  protected external address.

  Checked claims:
  * Each release keeps the caller's external data and loop fields.
  * The two linked images used on this path come from the loaded fixture.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- Reads outside the end pointer and pushed link still see their original bytes. -/
theorem InputRelease.readAt (release : InputRelease v finish ptr ret n saved t)
    {a : Word} {k : Nat} (lo : DisjointRead (sp - 8) 8 a k)
    (hi : DisjointRead (sp + 1992#64) 8 a k) :
    readLE t.mem a k = readLE v.mem a k := by
  rw [release.mem, Eval.Equal.popped, lo.read_store]
  exact hi.read_store _ _

/-- All the external images and 1856 bytes of loop fields survive a release. -/
theorem InputRelease.reads (release : InputRelease v finish ptr ret n saved t) :
    ComparedReads v.mem t.mem := by
  refine ⟨fun a k safe => release.readAt (safe.2.storeField 4096 8 (by decide))
    (safe.1.2.2.1.storeField 1992 8 (by decide)), ?_⟩
  intro off k hk
  have lo : DisjointRead (sp - 8) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  have hi : DisjointRead (sp + 1992#64) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    release.readAt (lo.field off.toNat k hk) (hi.field off.toNat k hk)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both EvalScript and sized delete are mapped at their linked addresses. -/
theorem Source.inputCode {deep : Bool} (src : Source hash m deep) (size : hash.length = 20) :
    Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m ∧
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete m := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  exact ⟨src.loaded (Segment.mappedWith (i := imageIndex coreAMD64EvalScriptBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide),
    src.loaded (Segment.mappedWith (i := imageIndex coreAMD64SizedDeleteBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
