import BtcLean.Impl.ISA.RV64.VerifyKeyHashClear
import BtcLean.Impl.ISA.RV64.VerifyStackRoom

/-!
  # Reusing the third payload slot for HASH160

  The copied key can occupy fewer than twenty bytes. Recover
  the pool addresses from growth and prove separation for the
  whole new allocation after the copied key is released.

  Checked claims:
  * The released pointer names the third payload slot.
  * The new twenty bytes avoid the retained items, array and local digest.
  * The allocator at this link returns that slot and preserves memory.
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
open Core.StackItems (withRegion)
open VerifySequencePool (respond atNew allocation)
open VerifySequenceFixture (bounded)

/-- The digest source remains live together with both original
items and all the array slots while the copy is constructed. -/
def retained [room : StackRoom (BitVec 64)] (ptr address array : Word)
    (signature key : List UInt8) : Word → Prop :=
  Eval.Payload.Sequence.protect (withRegion live room.buffer room.size)
    [(ptr, signature), (address, key)] array room.slots

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Twenty bytes in the third payload slot are separate from all
surviving items even if the copied key occupied fewer bytes. -/
theorem HandlerHistory.reuse
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 20 := by
  obtain ⟨_, _, _, _, earlier, _, _, _, _, _, _, _, _, step, _⟩ := origin
  have early := earlier sa kb
  obtain ⟨arr, addr⟩ := VerifySequencePool.hashLayout rfl step
  refine ⟨arr, addr, ?_⟩
  rw [arr]
  have space := (early.reserve (by decide : 20 ≤ 520)).array (by decide : 4 ≤ 2000)
  exact space.payloadFresh VerifySequencePool.access (by simp) (by simp)

/-- The third slot is available for the digest on the two-push path. -/
theorem FromHandler.reuse
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 20 :=
  origin.history.reuse sa kb

omit supplied in
/-- The linked copy site requests twenty bytes and receives the
vacant slot without changing the allocation count or guest memory. -/
theorem reuseReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 1912) (len : s.regs 10 = 20) :
    respond s = some (VerifyWitness.allocate s (payload 2)) := by
  rw [atNew pc, allocation, link, len]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
