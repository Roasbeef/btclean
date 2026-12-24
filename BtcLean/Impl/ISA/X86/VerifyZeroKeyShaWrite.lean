import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashLive

/-!
  # Hashing the empty copy of an empty key

  The checked constructor returns through its guard and the next
  CALL selects the third occupied slot. The reader allocation
  remains distinct from the signature.

  Checked claims:
  * The writer receives a zero length.
  * Its receiver holds the specification's initial state.
  * The digest destination remains zero and the locking script is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open Core.SequencePool (reader)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {sig hash signature : List UInt8} {address : Word}
  {last ctor back call : State} {m : Memory}

/-- The linked writer receives a zero length and the freshly initialized
constructor state, with the continuation frame intact. -/
structure ZeroKeyWriter (hash signature : List UInt8)
    (v back call : State) : Prop where
  /-- The constructor CALL and RET precede this writer invocation. -/
  prior : ∃ last ctor, Invoked (zeroKeyItems signature ++ [(0, [])]) v last ctor ∧
    Constructed ctor back
  /-- The writer is reached by the actual checked CALL. -/
  callAt : WriteAt 0 [] back call
  /-- R12 retains the original locking script. -/
  script : call.regs 12 = v.regs 12
  /-- The writer receives an initialized SHA state at its receiver. -/
  initial : Core.Sha.Initial call.mem (call.regs 7)
  /-- All linked text and both sets of initial values survive. -/
  images : Images call.mem
  /-- Both stacks lie outside the caller and service writes. -/
  frame : DigestFrame v.mem call.mem
  /-- The handler still owns the pending output and the signature. -/
  liveAt : ZeroKeyLive hash signature (Core.SequencePool.headers 4) call.mem

/-- With the mapped hash routines and the reached P2PKH input the caller
invokes Write with the empty key copy. -/
theorem ZeroKeyAtHash.write (h : ZeroKeyAtHash flags m sig hash signature s t u v)
    (images : Images v.mem) (size : hash.length = 20) :
    ∃ back call, ZeroKeyWriter hash signature v back call := by
  obtain ⟨req, out, last, alloc⟩ := h.allocate images
  obtain ⟨ctor, entry⟩ := alloc.invoke images h.2.1.supply
  obtain ⟨back, done⟩ := entry.construct
  have slot : back.regs 13 = Core.SequencePool.headers 4 + 48 :=
    done.2.2.2.2.2.2.2.1.trans entry.slot
  have space := digestSpaceOnly h.space
  have stack := activeNullOnly (nullDigestStack (entry.frame done.frame) h.2.1.main h.space)
  obtain ⟨call, step⟩ :=
    entry.writeAt done (zeroKeyShaInput stack slot)
  have keep : ShaFrame ctor.mem call.mem := by rw [step.mem]; exact done.frame.push _
  have frame := entry.frame keep
  have current := activeNullOnly (nullDigestStack frame h.2.1.main h.space)
  have next := (entry.images.path done.trace).path step.path
  obtain ⟨result, bytes⟩ := entry.resultAt keep
  refine ⟨back, call, ⟨last, ctor, entry, done⟩, step,
    step.regs.1.trans (done.2.2.2.2.2.2.1.trans entry.script), ?_,
    next, frame, next.text, next.code, next.ripe, current, space, result, bytes,
    digestSuffix frame size h.2.2.2.2.2.2, (entry.supply.path done.trace).path step.path⟩
  rw [step.receiver]
  exact step.state.shared

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
