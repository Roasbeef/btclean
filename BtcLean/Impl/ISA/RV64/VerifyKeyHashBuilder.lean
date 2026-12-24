import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperMemory
import BtcLean.Impl.ISA.RV64.VerifyScriptSigCall

/-!
  # The reached RV64 Core signature builder

  The builder arguments come from the base path of the linked helper.
  The two inline objects occupy adjacent 32-byte regions of its frame.

  Checked claims:
  * The complete script code is stored beside an empty signature push object.
  * The checker address, input vectors and saved registers survive the copy.
  * The linked call has a checked target and a return link at offset 388.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig script hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

section AnyRoom

variable [room : StackRoom (BitVec 64)]

/-- The signature builder receives an empty inline destination and the complete
unlocking signature vector. Its caller retains the script code and both inputs. -/
structure AtBuilder (script signature key : List UInt8) (ptr address array : Word)
    (t b : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- The signature helper reaches this call after at most one allocator reply. -/
  trace : CodeSteps script.length t b
  /-- The PC and saved link name the builder and its continuation. -/
  call : b.pc = coreRV64BuildSignatureScriptBase ∧ b.regs 1 = coreRV64EvalCheckSigBase + 388
  /-- The first argument is the second CScript and the second argument is the signature. -/
  args : b.regs 10 = checkFrame + 88 ∧ b.regs 11 = array
  /-- Both global registers retain their original values. -/
  globals : b.regs 3 = t.regs 3 ∧ b.regs 4 = t.regs 4
  /-- The helper keeps its frame, vector addresses and checker arguments. -/
  liveRegs : CheckLive array b.regs ctx.flags
  /-- The saved link, nonvolatile registers and guard remain available. -/
  saved : CheckSaved t.regs b.mem
  /-- The writes are confined to the helper frame and its script buffer. -/
  frame : CodeFrame script.length 240 t.mem b.mem
  /-- The first CScript has version zero and holds the entire script code. -/
  code : StoredCode script b.mem
  /-- The builder destination starts empty. -/
  blank : BlankPush b.mem
  /-- The interpreter still owns both original inputs and the reader. -/
  store : SignatureStore b.mem signature key ptr address array
  /-- Both reads used by a stack check return the fixed guard. -/
  guards : readLE b.mem 0xd04a98 8 = 0x6028 ∧ readLE b.mem 0x6028 8 = 0xc0ffee
  /-- The linked image and the original locking script are intact. -/
  loaded : ScriptImage script b.mem
  /-- The linked builder remains mapped at the reached destination. -/
  image : Text.Mapped b.pc coreRV64BuildSignatureScript b.mem
  /-- Every byte of the builder lies in an executable range. -/
  exec : TextAccess permissions b.pc coreRV64BuildSignatureScript.size

/-- The signature helper saves the actual flag word and transfers the
two live script objects to the builder without disturbing the saved caller. -/
theorem SigCall.builder {ctx : LoopFrame}
    (h : SigCall script signature key ptr address array ctx.flags t) :
    ∃ b, AtBuilder script signature key ptr address array t b ctx := by
  have small := h.size.2
  have text := h.image.mapped small (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  have cell : readLE t.mem 0xd04a98 8 = 0x6028 := h.image.field small rfl (by decide)
  obtain ⟨u, init, site, liveAt, start, stop, gp, tp, saved, localFrame⟩ :=
    saveCheck (r := t.regs) text ex (by rw [← h.args.1]; exact h.args) cell h.guard
  rw [← h.args.1] at init
  obtain ⟨w, copied⟩ := storeCode site (h.image.trace init) liveAt start stop h.size.1 small
  obtain ⟨b, jump, pc, link, dst, src, same, blank, writes⟩ :=
    jumpToBuilder (copied.image.mapped small (imageIndex coreRV64EvalCheckSigBase) rfl
      (by decide +kernel)) ex copied.regs
  rw [← copied.pc] at jump
  have lower : CodeFrame script.length 120 u.mem b.mem := fun a n gap buf =>
    (writes _ _ (gap.storeField 88 32 (by decide))).trans (copied.frame _ _ gap buf)
  have frame : CodeFrame script.length 240 t.mem b.mem := fun a n gap buf =>
    (lower _ _ (by simpa using gap.storeField 0 120 (by decide)) buf).trans (localFrame a n gap)
  have buf : codeBuffer.toNat = 0x4700000 := rfl
  have image := copied.image.trace jump
  have code : StoredCode script b.mem := copied.stored.after <| codeReads_of_frame small writes
    (away (by decide)) (away (by decide)) fun _ => away (by decide)
  have above {a : Word} {n : Nat} (fit : a.toNat + n ≤ 0x8000) :
      28 < script.length → DisjointRead codeBuffer script.length a n := fun _ => away (by omega)
  refine ⟨b, (copied.path.prepend init).append jump, ⟨pc, link⟩, ⟨dst, src⟩,
    ⟨(same 3 (by decide)).trans (copied.globals.1.trans gp),
      (same 4 (by decide)).trans (copied.globals.2.trans tp)⟩, ?_, ?_, frame, code,
    blank, h.storeAfter frame, ⟨image.field small rfl (by decide),
      (frame _ _ (away (by decide)) (above (by decide))).trans h.guard⟩, image, ?_, ?_⟩
  · simpa (disch := decide) only [CheckLive, same] using copied.regs
  · have read : ∀ i, i + 8 ≤ 120 → readLE b.mem (checkFrame + 120 + word i) 8 =
        readLE u.mem (checkFrame + 120 + word i) 8 := by
      intro i hi
      have at' : (checkFrame + 120 + word i).toNat = (checkFrame + 120).toNat + i := by
        have top : (checkFrame + 120).toNat + 120 ≤ 0x8000 := by decide
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have top : (checkFrame + 120).toNat + 120 ≤ 0x8000 := by decide
      exact lower _ _ ((away (by decide) : DisjointRead checkFrame 120 (checkFrame + 120) 120).field
        i 8 hi) (above (by omega))
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅⟩ := saved
    exact ⟨(read 112 (by decide)).trans a₁, (read 104 (by decide)).trans a₂,
      (read 96 (by decide)).trans a₃, (read 88 (by decide)).trans a₄,
      (read 80 (by decide)).trans a₅, (read 72 (by decide)).trans a₆,
      (read 64 (by decide)).trans a₇, (read 56 (by decide)).trans a₈,
      (read 48 (by decide)).trans a₉, (read 40 (by decide)).trans b₁,
      (read 32 (by decide)).trans b₂, (read 24 (by decide)).trans b₃,
      (read 16 (by decide)).trans b₄, (read 0 (by decide)).trans b₅⟩
  · rw [pc]
    exact image.mapped small (imageIndex coreRV64BuildSignatureScriptBase) rfl (by decide +kernel)
  rw [pc]
  exact executable .buildSignature (by decide +kernel)

end AnyRoom

/-- The P2PKH interpreter path enters the builder with its 25-byte script code. -/
theorem AtSigCall.builder (h : AtSigCall hash signature key ptr address array s t)
    (size : hash.length = 20) :
    ∃ b, AtBuilder (keyHashScript hash) signature key ptr address array t b := by
  obtain ⟨_, _, _, caller, _⟩ := h.active.caller
  exact (h.toVector.toSigCall h.signed caller.key size).builder

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
