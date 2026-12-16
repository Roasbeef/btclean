import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReader

/-!
  # The interpreter fields after reader release

  The reader's capacity is separate from every byte in the
  retained four-slot array. The concrete service returns to
  the guard check after the three caller writes.

  Checked claims:
  * Both saved frames, original text and false header survive.
  * The interpreter status word is cleared before the caller tests the stack.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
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
variable {next : State} {a : Word}
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The sized reader delete returns to the success epilogue,
leaving the published null header and both callers live. -/
structure FalseReleased (hash : List UInt8) (array : Word) (next back : State)
    (deep : Bool := false) : Prop where
  /-- The checked request used the full retained allocation. -/
  via : Eval.Payload.ViaDelete permissions (withRegion live array 96) respond
    coreAMD64EvalScriptBase sp (reader 20) 20 next back
  /-- The guard and register reloads are next. -/
  pc : back.pc = coreAMD64EvalScriptBase + 1438
  /-- The original segment and frame registers are intact. -/
  regs : back.fsBase = 0x6000 ∧ back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1
  /-- The retained array contains the null item. -/
  head : Core.Output.Header back.mem (sp + 1984#64) array (array + 24) (array + 96#64)
  /-- The top has no backing allocation or bytes. -/
  item : Core.Output.Header back.mem array 0 0 0
  /-- The original saved registers and return links survive. -/
  caller : Caller back.mem
  /-- The locking program and loader images survive. -/
  source : Source hash back.mem deep
  /-- The interpreter reports a successful execution. -/
  ok : (readLE back.mem (registers 9) 4).truncate 32 = 0

/-- The reader release is separate from the retained main array.
The only writes to the protected state are the opcode position,
success status and release link. -/
theorem AtFalse.released (h : AtFalse hash signature key ptr address array v u next copy deep)
    (size : hash.length = 20) :
    ∃ back, FalseReleased hash array next back deep := by
  obtain ⟨back, via, loc, tls, top, bp, yes, keep⟩ := h.freeReader size
  obtain ⟨_, _, old, _⟩ := h.via
  have slots := old.start.resources.2.2.2
  have same (a k) (span : Span (withRegion live array 96) a k)
      (link : DisjointRead (sp - 8) 8 a k) (pos : DisjointRead (sp + 108#64) 4 a k)
      (status : DisjointRead (registers 9) 4 a k) :
      readLE back.mem a k = readLE next.mem a k :=
    (keep _ _ span link).trans (Eval.final_read pos (fun _ => status))
  refine ⟨back, via, loc, ⟨tls, top, bp, yes⟩, h.head.after ?_, h.item.after ?_,
    h.caller.after ?_, h.source.after ?_, ?_⟩
  · intro i hi
    apply same
    · exact ((held (a := sp + 1984#64) (n := 24) (by decide)).field i 8 hi).mono
        fun _ x => .inl x
    all_goals exact (show DisjointRead _ _ (sp + 1984#64) 24 from
        separate (by decide) (by decide) (by decide)).field i 8 hi
  · intro i hi
    have fit := hi.trans (by decide : 24 ≤ 96)
    exact same _ _ ((Core.StackItems.regionSpan live slots.2.1.1).field i 8 fit)
      ((slots.apart (held (by decide))).flip.field i 8 fit)
      ((slots.apart (held (by decide))).flip.field i 8 fit)
      ((slots.apart (held (by decide))).flip.field i 8 fit)
  · intro a k span scratch write _ status
    exact same _ _ (span.mono fun _ x => .inl x) (scratch.storeField 4096 8 (by decide))
      (write.storeField 108 4 (by decide)) status
  · intro a k ext
    exact same _ _ (ext.1.1.mono fun _ x => .inl x) (ext.2.storeField 4096 8 (by decide))
      (ext.1.2.2.1.storeField 108 4 (by decide)) (ext.1.2.2.2 (by decide))
  rw [keep _ _ ((held (by decide)).mono fun _ x => .inl x)
    (separate (by decide) (by decide) (by decide)), Eval.reportSuccess, ite_eq_right (by decide)]
  rw [Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
