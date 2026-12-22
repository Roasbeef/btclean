import BtcLean.Impl.ISA.RV64.VerifyBackupPublish
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAdvance

/-!
  # The RV64 locking loop after HASH160

  The interpreter tests the combined depth of the two stacks after
  installing the digest. The caller includes a saved vector when
  P2SH is set. That vector is outside both stacks the test counts.

  Checked claims:
  * The actual loop resumes with three items and the commitment unread.
  * The frame relates both register saves to the same original invocation.
  * The flag word, branch selector and optional backup survive every response.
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
open KeyHash (Stacked HandlerHistory Continued PreservesCaller)

/-- A continuation refers to the same locking call and preserves
the low words needed to return through both saved frames. -/
def ReturnFrame (s t : State) (r : Nat → Word) (m : Memory) : Prop :=
  r = s.regs ∧ PreservesCaller t.mem m

/-- The linked depth check follows the real digest release and
leaves all three items, the original caller and any saved copy live. -/
structure Published (flags : Flags) (hash signature key : List UInt8)
    (ptr address array fresh : Word) (s t out w : State) : Prop where
  /-- The actual pop, allocation, copy, release and stack check share the same state. -/
  path : ∃ y, Stacked ptr address array fresh signature key out y ∧
    Continued ptr address array hash signature key y w (registers flags 13) (ReturnFrame s t)
  /-- The selector installed by the locking call retains the original P2SH bit. -/
  bit : readLE w.mem (sp + 8) 8 = registers flags 13 &&& 1
  /-- The saved stack is empty or owns the two original payloads as selected. -/
  saved : SavedPair flags w.mem signature key

/-- Every reached digest return leads back to the locking loop
with the commitment still unread, for both branches of the selector. -/
theorem HashEntry.resume (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (bit : readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1)
    (pair : SavedPair flags out.mem signature.data key.data) :
    ∃ w, Published flags hash signature.data key.data ptr address array fresh s t out w := by
  obtain ⟨y, run, flag, head, buffers⟩ := h.publish seq size done
  have frame : ReturnFrame s t s.regs y.mem := by
    refine ⟨rfl, ?_⟩
    intro a fit low gap
    exact (run.caller a fit low gap).trans (done.frame.caller a fit low gap)
  obtain ⟨_, exit⟩ := h.exit
  obtain ⟨w, next⟩ := run.advanceFrom (outer := ReturnFrame s t) (h.history size done)
    done.result done.control size done.loop h.lock.call.2.2.1 h.lock.call.2.2.2.1
    h.state exit h.active h.args.1 frame
  refine ⟨w, ⟨y, run, next⟩, ?_, ?_⟩
  · rw [next.2.2.1]
    exact flag.trans bit
  rw [next.2.2.1]
  exact pair.after (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2 head buffers

/-- Every independent choice of the four hash scratch memories
returns to the locking loop with the digest above the key and signature. -/
theorem HashEntry.stackHash (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20) :
    DigestThrough flags sig hash signature key ptr address array fresh t (fun out =>
      ∃ w, Published flags hash signature.data key.data ptr address array fresh s t out w) :=
  (h.digest seq size).extend (fun _ done bit pair _ => h.resume seq size done bit pair)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
