import BtcLean.Impl.ISA.RV64.VerifyBackupComplete
import BtcLean.Impl.ISA.RV64.VerifyNullPublish
import BtcLean.Impl.ISA.RV64.VerifyVectorAdvance

/-!
  # The next iteration after HASH160

  Checked claims:
  * The depth test returns to the locking interpreter with three occupied slots and the saved pair.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State} {a : Word}
open VerifyWitness (low)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open SequencePool (payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {w : State} {fresh : Word}
variable {y out : State}
open KeyHash (VectorStacked VectorContinued)

/-- The linked depth check follows the real digest release and
leaves all three items, the original caller and any saved copy live. -/
structure NullPublished (flags : Flags) (hash key : List UInt8)
    (array fresh : Word) (s t out w : State) : Prop where
  /-- The actual pop, allocation, copy, release and stack check share the same state. -/
  path : ∃ y, VectorStacked 0 (payload 1) array fresh [] key out y ∧
    VectorContinued 0 (payload 1) array hash [] key y w (registers flags 13) (ReturnFrame s t)
  /-- The selector installed by the locking call retains the original P2SH bit. -/
  bit : readLE w.mem (sp + 8) 8 = registers flags 13 &&& 1
  /-- The saved stack is empty or owns the original pair as selected. -/
  saved : SavedNullPair flags w.mem key

/-- Every reached digest return leads back to the locking loop
with the commitment still unread, for both branches of the selector. -/
theorem NullHashEntry.resume (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (bit : readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1)
    (pair : SavedNullPair flags out.mem key.data) :
    ∃ w, NullPublished flags hash key.data array fresh s t out w := by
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
  exact pair.after seq.bounds.2 head buffers

/-- Every independent choice of the four hash scratch memories
returns to the locking loop with the digest above the key and signature. -/
theorem NullHashEntry.stackHash (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20) :
    NullDigestThrough flags sig hash key array fresh t (fun out =>
      ∃ w, NullPublished flags hash key.data array fresh s t out w) :=
  (h.digest seq size).extend (fun _ done bit pair _ => h.resume seq size done bit pair)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
