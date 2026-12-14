import BtcLean.Impl.ISA.RV64.VerifySplitPoolRuntime
import BtcLean.Impl.ISA.RV64.EvalDupDelete

/-!
  # Concrete RV64 OP_DUP allocations across two scripts

  The unlocking interpreter has retired its reader. A temporary
  of the same size fits in that reader's slot, separately from
  the inherited header and data. The linked stack growth call
  allocates a larger header array and a distinct second payload.

  Checked claims:
  * The temporary request at the OP_DUP continuation selects
    fresh storage with the exact requested size.
  * The insertion uses the checked full-stack growth service.
  * The final sized delete preserves all remaining storage.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open SequencePool
open VerifyWitness (allocate)
open Eval.Payload.Sequence (protect retain)

variable {live keep : Word → Prop} {sp slot buf ptr dest top : Word}
    {s t u v : State} {n : Nat} {bytes : List UInt8}

/-- The OP_DUP allocation link selects the reader slot for the
requested length without advancing the payload index. -/
theorem dupReply (pc : s.pc = coreRV64EvalScriptBase + 0x20f6be)
    (ra : s.regs 1 = coreRV64EvalScriptBase + 4672)
    (arg : s.regs 10 = word n) (size : n ≤ 520) :
    respond s = some (allocate s (reader n)) := by
  rw [atNew pc, allocation, ra, arg, sizeWord (by omega)]
  rfl

/-- With the inherited singleton still live, the temporary occupies
fresh storage for the entire payload. -/
theorem dupAllocate (low : Low live)
    (pushed : Verify.Pushed permissions live respond coreRV64EvalScriptBase 0x5300 sp
      buf slot ptr bytes s t)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520) (start : State) :
    Eval.Dup.Allocate permissions (protect live [(ptr, bytes)] slot 1) respond
      coreRV64EvalScriptBase (Verify.child sp) bytes.length start := by
  obtain ⟨rfl, rfl⟩ := inherited pushed
  have early : Earlier live [(payload 0, bytes)] := low.empty.append (by decide) bound
  intro call _ pc _ _ _ _ ra arg
  exact ⟨_, dupReply pc ra arg bound, VerifyPairExample.allocated ..,
    reader_fresh access (early.belowReader (by simp) (by decide : 1 ≤ 2000))
      (by decide : 0 ≤ 520) pos (by omega)⟩

/-- A reached temporary allocation determines its concrete address. -/
theorem dupAddress (path : Eval.Numeric.ViaNew permissions keep respond
    (coreRV64EvalScriptBase + 0x20f6be) (coreRV64EvalScriptBase + 4672)
    top (word n) dest u v) (size : n ≤ 520) : dest = reader n := by
  obtain ⟨call, back, _, pc, _, _, _, ra, arg, reply, _, out, _⟩ := path
  rw [dupReply pc ra arg size] at reply
  cases Option.some.inj reply
  exact out.symm

/-- The full inherited array doubles its capacity. The service
supplies a fresh second payload, the optional bulk copy and the
old array's sized release at the linked growth call. -/
theorem dupAppend (low : Low live)
    (pushed : Verify.Pushed permissions live respond coreRV64EvalScriptBase 0x5300 sp
      buf slot ptr bytes s t)
    (bound : bytes.length ≤ 520)
    (invoked : Eval.Dup.Invoke permissions live respond coreRV64EvalScriptBase 0x5300
      (Verify.child sp) slot ptr dest bytes u v) :
    Eval.Payload.AppendRuntime permissions (retain live [(ptr, bytes)] dest bytes.length)
      respond coreRV64EvalScriptBase 0x5300 (Verify.child sp) slot dest bytes.length v := by
  obtain ⟨rfl, rfl⟩ := inherited pushed
  obtain ⟨_, _, _, _, _, path, _⟩ := invoked
  obtain rfl := dupAddress path bound
  have early : Earlier live [(payload 0, bytes)] := low.empty.append (by decide) bound
  obtain ⟨header, item, release⟩ := growAt early (by simp) bound bound (Verify.child sp) v
  exact ⟨header, item, fun _ _ _ => moves _, release⟩

/-- The reached sized delete of the OP_DUP temporary returns with
the caller registers and all protected memory unchanged. -/
theorem dupReleases (live : Word → Prop) (sp ptr : Word) (n : Nat) (s : State) :
    Eval.Dup.Releases permissions live respond coreRV64EvalScriptBase sp ptr n s := by
  intro call req
  exact ⟨_, atDelete req.2.1, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
