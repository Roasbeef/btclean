import BtcLean.Impl.ISA.X86.VerifyUnlockPopCall

/-!
  # Deleting the matching Boolean in the linked x86-64 caller

  The helper uses the observed one-byte header and the caller's link.
  Its transfer to sized delete leaves the signature and key allocated.

  Checked claims:
  * `BooleanPop.tailCall` reaches the delete with the exact slot and size.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Equal (afterPop afterPopRead)
variable {t pop : State}

/-- The checked helper has reached sized delete at the matching
caller's stack pointer with the original +12725 link. -/
structure BooleanDelete (array : Word) (pop req : State) : Prop where
  /-- The helper transfers control without an intervening response. -/
  trace : CheckedTrace permissions pop req
  /-- The target is the pinned sized delete. -/
  pc : req.pc = coreAMD64SizedDeleteBase
  /-- The ABI includes the original return address. -/
  entry : LibraryEntry req (coreAMD64EvalScriptBase + 12725)
  /-- The original thread segment is unchanged. -/
  tls : req.fsBase = 0x6000
  /-- The restored frame pointer belongs to the interpreter. -/
  bp : req.regs 5 = sp + 1840
  /-- The restored main object is in RBX. -/
  stack : req.regs 3 = sp + 1984#64
  /-- R12 holds the original locking script. -/
  script : req.regs 12 = registers 6
  /-- RDI points at the third payload. -/
  ptr : req.regs 7 = payload 2
  /-- RSI is the capacity of the one-byte allocation. -/
  size : req.regs 6 = 1
  /-- Only the helper spills and the occupied end changed. -/
  mem : req.mem = afterPop pop.mem (sp - 48) (pop.regs 5) (sp + 1984#64)
    (readLE pop.mem (pop.fsBase + 40) 8) array

/-- On a matching comparison the popstack helper takes the nonnull
path with the actual one-byte payload and jumps to sized delete. -/
theorem BooleanPop.tailCall (call : BooleanPop t pop)
    (h : BooleanResult hash signature key array ptr address v u t)
    (same : Hash160.hash160 key = hash) :
    ∃ req, BooleanDelete array pop req := by
  have apart (a n) (area : Span live a n) : DisjointRead a n array 96 :=
    (h.pair.2.2.apart (prior _ area)).flip
  have high : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have slot := (apart (sp - 8) 8 (held (by decide))).field 48 24 (by decide)
  have main := h.header.after (out := pop.mem) fun i hi => by
    rw [call.mem]; exact (high.field i 8 hi).read_store _ _
  have item := h.item
  simp only [same, decide_true] at item
  have last := item.1.after (out := pop.mem) fun i hi => by
    rw [call.mem]; exact (slot.field i 8 hi).read_store _ _
  have spAt : pop.regs 4 = sp - 48 + 40 := call.entry.1
  have step := Eval.Equal.popStack (p := permissions) (f := pop.flags)
    (r := pop.regs) (fs := pop.fsBase) (low := sp - 48) (ptr := payload 2)
    call.code (executable (by decide) (by decide +kernel)) spAt call.saved call.arg
    main last (by decide) (writable (by decide) (by decide)) (readable (by decide))
    (writable (by decide) (by decide)) (readable (by decide)) h.pair.2.2.1.2.1
    (by rw [call.tls]; exact readable (by decide))
    (separate (by decide) (by decide) (by decide))
    (by rw [call.tls]; exact separate (by decide) (by decide) (by decide))
    (apart _ _ (held (by decide)))
    (by rw [call.tls]; exact separate (by decide) (by decide) (by decide))
    (apart _ _ (held (by decide)))
  rw [show coreAMD64PopStackBase + 0 = pop.pc from call.pc.symm] at step
  obtain ⟨req, trace, pc, tls, mem, top, stack, bp, script, arg, len⟩ := step.2
  have link := call.entry.2.2.2.2.1
  rw [call.entry.1] at link
  have returnAt : readLE req.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 12725 := by
    rw [mem]
    exact (afterPopRead (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans link
  exact ⟨req, trace, pc, libraryEntry top
    (trace.direction.trans call.entry.2.2.1) returnAt (by decide),
    tls.trans call.tls, bp.trans call.bp, stack, script.trans call.script, arg, len, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
