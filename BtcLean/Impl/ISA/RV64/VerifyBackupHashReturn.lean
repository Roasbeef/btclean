import BtcLean.Impl.ISA.RV64.VerifyBackupHashWrite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashControl

/-!
  # RV64 digest return with the original flag argument

  The inherited hash proof now records which state actually entered
  the handler. The entry equality keeps the stack, flag word and
  frame attached to that instance for all four service responses.

  Checked claims:
  * The controls retain the exact flag word of the locking call.
  * The returned digest and both preserved regions refer to this handler.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)

/-- The return to the measured interpreter with the digest of the
selected public key and the precise frame of its incoming call. -/
structure DigestReturn (flags : Flags) (signature key : List UInt8)
    (ptr address array fresh : Word) (t out : State) : Prop where
  /-- The local vector holds HASH160 of the selected public key. -/
  result : Hashed signature key ptr address array fresh out
  /-- All loop registers still have their values at entry. -/
  loop : Eval.Dup.LoopRegs t.regs out.regs
  /-- The two receiver regions and scratch are separate from the caller. -/
  frame : HashFrame t.mem out.mem
  /-- The consensus word, cursor and charge survive all four service calls. -/
  control : LoopData out.mem (registers flags 13)

/-- The base-version interpreter slots hold the measured script,
actual consensus word, caller's execution record and checker pointer. -/
theorem HashEntry.control (h : HashEntry flags sig hash signature key ptr address array fresh s t) :
    LoopData t.mem (registers flags 13) := by
  obtain ⟨_, frame⟩ := h.exit
  obtain ⟨_, _, _, _, arg, checker, _, record, _⟩ := h.lock.call
  obtain ⟨_, script, word, data, object⟩ := h.args
  exact ⟨h.reader.2.1, h.reader.1, h.fields, frame.alt, frame.last,
    script, word.trans arg, data.trans record, object.trans checker⟩

/-- At the fourth return the digest, control words and frame all
come from the particular checked entry that began this computation. -/
theorem HashEntry.returned (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (run : RipemdFinalizing sig hash signature.data key.data ptr address array fresh
      one two three x z v w u y (Eq t)) (four : Memory) :
    DigestReturn flags signature.data key.data ptr address array fresh t
      (ripemdFinalized four y) := by
  have first := run.1.1.1.writing
  obtain ⟨_, rfl, loop, frame⟩ := first.origin
  exact ⟨run.hashed four, fun j hj => (run.loop four j hj).trans (loop j hj),
    fun a n gap dst => (run.outside four gap dst).trans (frame a n gap dst),
    run.keepControl four (first.controlFrom (by rintro _ rfl; exact h.control))⟩

omit supplied in
/-- Neither constructor nor any method response may overwrite a
saved word or payload, including the live P2SH branch selector. -/
theorem DigestReturn.preserves {left right : List UInt8}
    (h : DigestReturn flags left right ptr address array fresh t out) :
    readLE out.mem (sp + 8) 8 = readLE t.mem (sp + 8) 8 ∧
      KeepsRegion t.mem out.mem (sp + 80) 24 ∧ KeepsRegion t.mem out.mem backup 3072 := by
  refine ⟨h.frame _ _ (away (by decide)) (away (by decide)), ?_, ?_⟩
  · intro i k fit
    have low : DisjointRead 0x7000 3224 (sp + 80) 24 := away (by decide)
    have dst : DisjointRead (reader 20) 20 (sp + 80) 24 := away (by decide)
    exact h.frame _ _ (low.field i k fit) (dst.field i k fit)
  intro i k fit
  have low : DisjointRead 0x7000 3224 backup 3072 := away (by decide)
  have dst : DisjointRead (reader 20) 20 backup 3072 := away (by decide)
  exact h.frame _ _ (low.field i k fit) (dst.field i k fit)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
