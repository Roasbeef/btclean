import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperMemory

/-!
  # The reached RV64 Core signature builder

  The builder arguments come from the base path of the linked helper.
  The two inline objects occupy adjacent 32-byte regions of its frame.

  Checked claims:
  * The complete locking script lies beside an empty signature push object.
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

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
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

/-- The signature builder receives an empty inline destination and the complete
unlocking signature vector. Its caller retains the script code and both inputs. -/
structure AtBuilder (hash signature key : List UInt8) (ptr address array : Word)
    (t b : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- The signature helper takes finitely many checked steps to this call. -/
  trace : CheckedTrace permissions t b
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
  /-- The writes are confined to the private helper frame. -/
  frame : Framed t.mem b.mem checkFrame 240
  /-- The stored version is zero and the script length is 25. -/
  lengths : CheckLengths b.mem
  /-- The script bytes are precisely the original P2PKH program. -/
  code : Core.ScriptRange b.mem (checkFrame + 56) (checkFrame + 81)
    (118 :: 169 :: 20 :: (hash ++ [136, 172]))
  /-- The builder destination starts empty. -/
  blank : BlankPush b.mem
  /-- The interpreter still owns both original inputs and the reader. -/
  store : SignatureStore b.mem signature key ptr address array
  /-- The linked builder remains mapped at the reached destination. -/
  image : Text.Mapped b.pc coreRV64BuildSignatureScript b.mem
  /-- Every byte of the builder lies in an executable range. -/
  exec : TextAccess permissions b.pc coreRV64BuildSignatureScript.size

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The signature helper saves the actual flag word and transfers the
two live script objects to the builder without disturbing the saved caller. -/
theorem VectorAtSigCall.builderWith {ctx : LoopFrame}
    (h : VectorAtSigCall hash signature key ptr address array s t ctx)
    (signed : 0 < signature.length)
    (cell : readLE t.mem 0xd04a98 8 = 0x6028) (guard : readLE t.mem 0x6028 8 = 0xc0ffee)
    (size : hash.length = 20) : ∃ b, AtBuilder hash signature key ptr address array t b ctx := by
  have text := h.image
  have ex := h.exec
  rw [h.args.1] at text ex
  obtain ⟨u, init, site, liveAt, start, stop, gp, tp, saved, localFrame⟩ :=
    saveCheck (bits := ctx.flags) (r := t.regs) (old := s.mem) (version := s.regs 21)
      (array := array) text ex (by rw [← h.args.1]; exact h.args) (by rw [← h.args.1]; exact h.bind)
      cell guard
  rw [← h.args.1] at init
  have code := init.mapped text ex.2
  obtain ⟨v, ready, copyPC, liveAtCopy, gp1, tp1, cursor, lengths, changed⟩ :=
    startCheckCopy code ex liveAt start stop
  rw [← site] at ready
  have loaded := ready.mapped code ex.2
  obtain ⟨w, path, callPC, liveAtCall, gp2, tp2, copied⟩ :=
    copyCheckScript loaded ex liveAtCopy cursor
  rw [← copyPC] at path
  obtain ⟨b, jump, pc, link, dst, src, same, blank, writes⟩ :=
    jumpToBuilder (path.mapped loaded ex.2) ex liveAtCall
  rw [← callPC] at jump
  have trace := ((init.trans ready).trans path).trans jump
  have image := h.active.image.trace trace
  have lower := checkLower changed copied.1 writes
  have frame : Framed t.mem b.mem checkFrame 240 :=
    fun a n gap => (lower _ _ (by simpa using gap.storeField 0 120 (by decide))).trans
      (localFrame a n gap)
  refine ⟨b, trace, ⟨pc, link⟩, ⟨dst, src⟩,
    ⟨(same 3 (by decide)).trans (gp2.trans (gp1.trans gp)),
      (same 4 (by decide)).trans (tp2.trans (tp1.trans tp))⟩, ?_,
    saved.after lower, frame, lengths.after copied.1 writes,
    inlineLock (h.active.image.trace (init.trans ready)) size copied writes,
    blank, h.afterFrame signed frame, ?_, ?_⟩
  · simpa (disch := decide) only [CheckLive, same] using liveAtCall
  · rw [pc]
    exact image.mapped size (imageIndex coreRV64BuildSignatureScriptBase) rfl (by decide +kernel)
  rw [pc]
  exact executable .buildSignature (by decide +kernel)

/-- The checked base path creates both script objects and enters the linked
signature builder with the same input vectors and the original checker address. -/
theorem AtSigCall.builder (h : AtSigCall hash signature key ptr address array s t)
    (size : hash.length = 20) : ∃ b, AtBuilder hash signature key ptr address array t b := by
  obtain ⟨_, _, _, caller, _⟩ := h.active.caller
  exact h.toVector.builderWith h.signed caller.cell caller.key size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
