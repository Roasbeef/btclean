import BtcLean.Impl.ISA.RV64.VerifyBackupComplete
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPublish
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
variable {sig : List UInt8} {flags : Flags} {signature : Script.Token}
open SequencePool (headers payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {w : State}
variable {y out : State}
open KeyHash (EmptyStacked VectorContinued)

/-- The linked depth check follows the real digest release and
leaves all three items, the original caller and any saved copy live. -/
structure ZeroKeyPublished (flags : Flags) (hash bytes : List UInt8)
    (s t out w : State) : Prop where
  /-- The actual pop, allocation, copy, release and stack check share the same state. -/
  path : ∃ y, EmptyStacked (firstPtr bytes) 0 (headers 4) 0 bytes [] out y ∧
    VectorContinued (firstPtr bytes) 0 (headers 4) hash bytes [] y w
      (registers flags 13) (ReturnFrame s t)
  /-- The selector installed by the locking call retains the original P2SH bit. -/
  bit : readLE w.mem (sp + 8) 8 = registers flags 13 &&& 1
  /-- The saved stack is empty or owns the original pair as selected. -/
  saved : SavedZeroKey flags w.mem bytes

/-- Every reached digest return leads back to the locking loop
with the commitment still unread, for both branches of the selector. -/
theorem ZeroKeyHashEntry.resume (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out)
    (bit : readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1)
    (pair : SavedZeroKey flags out.mem signature.data) :
    ∃ w, ZeroKeyPublished flags hash signature.data s t out w := by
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
  exact pair.after (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1 head buffers

/-- Every independent choice of the four hash scratch memories
returns to the locking loop with the digest above the key and signature. -/
theorem ZeroKeyHashEntry.stackHash (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ZeroKeyDigestThrough flags sig hash signature t (fun out =>
      ∃ w, ZeroKeyPublished flags hash signature.data s t out w) :=
  (h.digest seq size).extend (fun _ done bit pair _ => h.resume seq size done bit pair)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
