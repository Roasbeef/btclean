import BtcLean.Impl.ISA.X86.VerifySavedPairBuilderReturn

/-!
  # A complete inline signature push returns to EvalChecksig

  The payload and source header occupy adjacent inline bytes.
  The caller sees the published count and the actual signature
  bytes before any deletion or encoding check.

  Checked claims:
  * The inline branch returns the canonical push with the saved flags.
  * Both active input vectors and the locking object survive.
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

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer Earlier)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned : State}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The builder returned the script, preserving the original stack,
the copied locking program and the enclosing helper's own frame. -/
structure AtPush (hash signature key : List UInt8) (ptr address array data : Word)
    (s t done last : State) : Prop where
  /-- The caller returned with the encoded signature and the actual ABI values. -/
  returned : SignatureReturned signature array data s t done last
  /-- The original script, text and guard remain mapped. -/
  source : Source hash last.mem
  /-- The original signature and public key remain the two live stack entries. -/
  stack : MainStack permissions live last.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The other script object retains all twenty-five bytes of the locking program. -/
  locking : Core.Storage last.mem (helperSP + 48) (helperSP + 48) 25 ∧
    Core.ScriptRange last.mem (helperSP + 48) (helperSP + 73) (Script.payToPubKeyHashScript hash)
  /-- The helper can restore the registers saved at its entry. -/
  saved : HelperSaved last.mem s.regs
  /-- The helper's stack guard still matches the TLS value. -/
  guard : readLE last.mem (helperSP + 120) 8 = readLE last.mem (0x6000 + 40) 8
  /-- The saved checker pointer and base version have their original values. -/
  mode : readLE last.mem helperSP 8 = 0x4800 ∧ readLE last.mem (helperSP + 44) 4 = 0
  /-- The interpreter's call link is still on the stack. -/
  link : readLE last.mem (sp - 40) 8 = coreAMD64EvalScriptBase + 13704
  /-- The caller's initial Boolean byte remains untouched. -/
  initial : readLE last.mem (sp + 178) 1 = 1

/-- After the zero-byte suffix shift the builder appends the actual
signature inline and returns with both caller scripts and both input vectors. -/
theorem returnInline
    (shift : DirectShift signature stub back)
    (call : PayloadCall signature ptr x stub)
    (h : SignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) (size : hash.length = 20)
    (nonempty : 0 < signature.length) (short : signature.length ≤ 27) :
    ∃ done last, AtPayloadEnd signature pushObject back done ∧
      AtPush hash signature key ptr address array pushObject s t done last := by
  obtain ⟨done, point, frame⟩ := fillInline shift call h cap nonempty short
  have body : BodyReads y.mem done.mem := fun a k st ob _ => frame a k st ob
  have code := Eval.preserve (cap.trace.trans call.trace) h.image h.marker.start.start.exec
  rw [← shift.mem] at code
  obtain ⟨last, ret⟩ :=
    finishBuilder point h body (Eval.preserve point.path code h.marker.start.start.exec)
  have kept : HeaderReads out.mem last.mem := by
    intro a k st ob
    rw [ret.mem, frame _ _ st ob, h.ready.frame _ _ st ob]
  obtain ⟨loader, stack⟩ := h.marker.keepInputs (y := last) kept
  have locking := h.marker.keepLocking (y := last) size kept
  obtain ⟨saved, guard, mode, link, initial⟩ := h.marker.start.start.retained ret.reads
  exact ⟨done, last, point, ret, loader, stack, locking, saved, guard, mode, link, initial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
