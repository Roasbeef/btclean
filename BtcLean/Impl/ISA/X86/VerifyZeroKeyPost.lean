import BtcLean.Impl.ISA.X86.VerifyZeroKeyMethodSpills
import BtcLean.Impl.ISA.X86.VerifyZeroKeyMethodControl
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodExit
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodOutput

/-!
  # A false CHECKSIG result with an empty public key

  The helper returns success and stores zero in the result byte.
  Both items are still on the interpreter stack at this point.

  Checked claims:
  * EvalScript resumes at +13704 with its registers and fields.
  * The first slot owns a nonempty signature and the second owns nothing.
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

open Eval.Payload.Initial (zeroKeyItems)

variable {hash signature : List UInt8} {array : Word}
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

/-- The helper returns success to the last CHECKSIG with a false byte,
both original items and its caller's loop fields. -/
structure ZeroKeyPost (flags : Script.Flags) (hash signature : List UInt8)
    (origin done : State) : Prop where
  /-- The helper returned to the opcode's actual successor. -/
  pc : done.pc = coreAMD64EvalScriptBase + 13704
  /-- The return register indicates success and the decision byte is false. -/
  result : done.regs 0 = 1 ∧ readLE done.mem (sp + 178) 1 = 0
  /-- The original interpreter must discard its four stack arguments. -/
  frame : done.regs 4 = sp - 32 ∧ done.fsBase = 0x6000 ∧ done.directionFlag = false ∧
    done.regs 5 = sp + 1840 ∧ done.regs 12 = registers 6
  /-- The two occupied slots still lie in the four-slot main array. -/
  stack : ItemStack permissions live done.mem sp (Core.SequencePool.headers 4) 4
    (zeroKeyItems signature)
  /-- Both original callers and the conditional backup remain available. -/
  caller : ZeroKeyOriginal flags signature origin done.mem
  /-- The loaded image remains available outside the helper's scratch. -/
  source : Source hash done.mem
  /-- The reached handler retains all control and reader fields for interpreter exit. -/
  control : FalseControl done.mem
  /-- The current opcode is CHECKSIG. -/
  opcode : readLE done.mem (sp + 180#64) 4 = 172

/-- Storing the result byte preserves both callers, the source and
the two active items. -/
theorem ItemMethodRejected.stored
    (h : ItemMethodRejected hash signature (signatureSlot signature) 0 array entry back)
    (caller : ZeroKeyCheckCaller flags signature origin back.mem) :
    let heap := storeLE 1 back.mem (sp + 178) 0
    Source hash heap ∧ ZeroKeyOriginal flags signature origin heap ∧
    ItemStack permissions live heap sp array 4 (zeroKeyItems signature) ∧
    readLE heap (sp + 178) 1 = 0 := by
  have data := h.memory
  refine ⟨data.source.after ?_, caller.1.after ?_, data.stack.after ?_ ?_, ?_⟩
  · intro a n safe
    exact (safe.1.2.2.1.storeField 178 1 (by decide)).read_store ..
  · intro a n safe
    exact (safe.2.2.2.1.storeField 70 1 (by decide)).read_store ..
  · apply data.stack.header.after
    intro i hi
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (sp + 1984#64) 24).field i _ hi).read_store ..
  · intro a n away
    exact (away _ _ (held (by decide))).read_store ..
  rw [Btcd.RiscV.readByte]
  simp [storeLE]

/-- The checker's false return leads through the helper epilogue to
EvalScript +13704, with success in RAX and zero in the result byte. -/
theorem ZeroKeyBadMethod.leave {items : Core.StackItems.Items} {loop earlier : State}
    (h : ZeroKeyBadMethod flags hash signature origin target u entry back)
    (equal : ZeroKeyEqualAt hash (Core.SequencePool.headers 4) items loop earlier target)
    (size : hash.length = 20) :
    ∃ done, Returns permissions back (· = done) ∧
      ZeroKeyPost flags hash signature origin done := by
  obtain ⟨prev, checked, ip, s, pass, old, saved, guard, link, reads⟩ := h.spills
  obtain ⟨_, ⟨_, _, _, _, gate, _⟩, reject, _, caller⟩ := h
  obtain ⟨t, trace, pc, mem, tls, top, one⟩ := reject.output gate size
  obtain ⟨restored, same, pushed⟩ := checkerOutputSaved saved guard link false
  simp only [Bool.false_eq_true, ↓reduceIte] at restored same pushed
  obtain ⟨code, outer, stored, zero⟩ := reject.stored caller
  rw [← mem] at restored same pushed code outer stored zero
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  obtain ⟨before, done, steps, decoded, ret, next, keep, seg, rsp, ax, _, bp, a, _⟩ :=
    Eval.Checker.leave (f := t.flags) (fs := t.fsBase) (code.checkSigCode size) ex top
      (readable (by decide)) (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact same) (by rw [pushed]; decide)
  rw [← pc] at steps
  have suffixPath : CheckedTrace permissions t done := steps.tail ret
  obtain ⟨_, r5, r12, _⟩ := restored
  have kept : CheckerReads ip.mem done.mem := by
    rw [keep, mem]
    exact fun a k gap buf endPtr slot =>
      (slot.read_store ..).trans (reads a k gap buf endPtr slot)
  obtain ⟨control, opcode⟩ := old.start.control pass equal kept
  exact ⟨done, ⟨before, done, trace.trans steps, decoded, ret, rfl⟩, next.trans pushed,
    ⟨ax.trans one, by rw [keep]; exact zero⟩,
    ⟨rsp, seg.trans tls, suffixPath.direction.trans (trace.direction.trans reject.frame.2.2),
      (bp.trans r5).trans old.frame.1, (a.trans r12).trans old.frame.2⟩,
    keep.symm ▸ stored, keep.symm ▸ outer, keep.symm ▸ code, control, opcode⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
