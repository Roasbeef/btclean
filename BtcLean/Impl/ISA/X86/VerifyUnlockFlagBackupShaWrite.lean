import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupShaConstruct

/-!
  # The original public key at SHA-256 Write

  The checked constructor returns through its guard and the next
  CALL selects the third occupied payload. The independent reader
  allocation remains distinct from the original key and the copy.

  Checked claims:
  * The writer receives the original key and its precise length.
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

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open Core.SequencePool (reader)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {sig hash signature key : List UInt8} {address : Word}
  {last ctor back call : State} {m : Memory}

/-- The linked writer receives a verified key span and the freshly
initialized constructor state, with the continuation frame intact. -/
structure Writer (hash signature key : List UInt8) (ptr address : Word)
    (v back call : State) : Prop where
  /-- The constructor CALL and RET precede this writer invocation. -/
  prior : ∃ last ctor, Invoked (active ptr address signature key) v last ctor ∧
    Constructed ctor back
  /-- The writer is reached by the actual checked CALL. -/
  callAt : WriteAt (Core.SequencePool.payload 2) key back call
  /-- R12 retains the original locking script. -/
  script : call.regs 12 = v.regs 12
  /-- The writer receives an initialized SHA state at its receiver. -/
  initial : Core.Sha.Initial call.mem (call.regs 7)
  /-- RSI and RDX name all bytes of the second push. -/
  input : WriterInput key call
  /-- All linked text and both sets of initial values survive. -/
  images : Images call.mem
  /-- Both stacks lie outside the caller and service writes. -/
  frame : DigestFrame v.mem call.mem
  /-- The handler still owns the pending output and the original key. -/
  liveAt : RipemdLive hash signature key (Core.SequencePool.headers 4) ptr address
    (Core.SequencePool.payload 2) call.mem

/-- The initialized digest header and all twenty zero bytes
survive the constructor and the writer's pushed link. -/
theorem Invoked.resultAt {items : StackItems.Items} (h : Invoked items v last ctor)
    (keep : ShaFrame ctor.mem call.mem) :
    Output.Header call.mem (sp + 960#64) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
      ∀ i : Nat, i < 20 → call.mem (reader 20 + word i) = 0 := by
  have ctx : DisjointRead (sp + 1488#64) 104 (sp + 960#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have temp : DisjointRead (sp - 24) 24 (sp + 960#64) 24 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨h.result.after fun i hi => keep _ _ (ctx.field i 8 hi) (temp.field i 8 hi), ?_⟩
  intro i hi
  exact (keep.byte (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) hi).trans (h.bytes i hi)

/-- With the mapped hash routines and the reached P2PKH input
the caller invokes Write with exactly the copied key. -/
theorem AtHash.write (h : AtHash flags m sig hash signature key ptr address s t u v)
    (images : Images v.mem) (size : hash.length = 20) (bound : key.length ≤ 520) :
    ∃ back call, Writer hash signature key ptr address v back call := by
  obtain ⟨req, out, last, alloc⟩ := h.allocate images
  obtain ⟨ctor, entry⟩ := alloc.invoke images h.2.1.supply
  obtain ⟨back, done⟩ := entry.construct
  have slot : back.regs 13 = Core.SequencePool.headers 4 + 48 :=
    done.2.2.2.2.2.2.2.1.trans entry.slot
  have space := digestSpaceOnly h.space
  have stack := activeStackOnly (digestStack (entry.frame done.frame) h.2.1.main h.space)
  obtain ⟨call, step⟩ :=
    entry.writeAt done (stack.shaInput slot (held (by decide)) space)
  have keep : ShaFrame ctor.mem call.mem := by rw [step.mem]; exact done.frame.push _
  have frame := entry.frame keep
  have current := activeStackOnly (digestStack frame h.2.1.main h.space)
  have next := (entry.images.path done.trace).path step.path
  have top := step.regs.2.trans slot
  have src := current.shaInput top (held (by decide)) space
  obtain ⟨result, bytes⟩ := entry.resultAt keep
  refine ⟨back, call, ⟨last, ctor, entry, done⟩, step,
    step.regs.1.trans (done.2.2.2.2.2.2.1.trans entry.script), ?_,
    step.input src current ⟨current.storage.2.1.tail.tail.head.1, bound⟩,
    next, frame, next.text, next.code, next.ripe, current, space, result, bytes,
    digestSuffix frame size h.2.2.2.2.2.2, (entry.supply.path done.trace).path step.path⟩
  rw [step.receiver]
  exact step.state.shared

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
