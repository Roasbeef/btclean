import BtcLean.Impl.ISA.RV64.EvalEmptyDispatch
import BtcLean.Impl.ISA.RV64.VerifySequencePoolRuntime

/-!
  # The RV64 empty push through the stack limit test

  The vector grower allocates only the new header array. Its actual
  length request fixes the returned address in the verifier's pool.

  Checked claims:
  * The deterministic runtime returns the prescribed enlarged array.
  * The old reader remains intact and the pointer triple is null.
  * The linked limit test reaches the cursor branch below depth 1000.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Full

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)
open SequencePool (Earlier headers reader)
open VerifySequencePool (permissions respond)
open Sequence (retain)
open Spare (Held)

set_option maxRecDepth 65536

variable {live : Word → Prop} {guard canary old array buf a base : Word} {m : Memory}
  {s t : State} {r : Nat → Word} {d cap : Nat} {op : UInt8} {items : Items}

/-- The trace records dispatch, the single growth allocation, relocation,
release, the helper return and the depth test. -/
def ViaNull (live : Word → Prop) (old array : Word) (d : Nat) (s t : State) : Prop :=
  let base := coreRV64EvalScriptBase
  ∃ regs back, CheckedTrace permissions s ⟨base + -0x4b752, regs, s.mem⟩ ∧
    Called base s.regs regs old d ∧
    StackCopy.NullGrowth permissions live respond (base + -0x4b752) (s.regs 2 + -112)
      old array d ⟨base + -0x4b752, regs, s.mem⟩ back ∧ CheckedTrace permissions back t

/-- Dispatch and growth preserve every live executable image. -/
theorem ViaNull.mapped {code : Array (BitVec 8)}
    (run : ViaNull live old array d s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess permissions a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, _, calls, tail⟩ := run
  exact tail.mapped (calls.mapped image ex span) ex.2

/-- A bounded empty push at a full stack leaves the original reader
intact, places a null slot after the prior items and passes the limit. -/
theorem nullPush
    (env : Layout permissions (retain live items (reader cap) cap) m coreRV64EvalScriptBase
      guard canary r (headers items.length) (reader cap) items.length cap [])
    (ok : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (opcode : readLE m (r 2 + 204) 4 = word op.toNat) (low : op.toNat ≤ 78)
    (early : Earlier live items) (small : items.length < 1000)
    (bound : cap ≤ 520) :
    let base := coreRV64EvalScriptBase
    let old := headers items.length
    let array := headers (2 * items.length)
    let held := retain live items (reader cap) cap
    ∃ t, ViaNull held old array items.length ⟨base + 400, r, m⟩ t ∧
      Heap.Fresh (StackCopy.beforeMove held old items.length)
        permissions.readable permissions.writable 0 0 array (48 * items.length) ∧
      t.pc = base + 508 ∧ Held r t.regs ∧ t.regs 24 = -1 ∧
      Result held r old array (reader cap) 0 items.length cap [] m t.mem := by
  obtain ⟨regs, path, site⟩ := env.dispatchNull ok version active opcode low
  have src : readLE m (regs 12 + 8) 8 = readLE m (regs 12) 8 := by
    rw [site.2.2.2.1, env.reader.1.1, env.reader.1.2.1]
    simp [word]
  let base := coreRV64EvalScriptBase
  let old := headers items.length
  have alloc : StackCopy.GrowRuntime permissions
      (StackCopy.beforeMove (retain live items (reader cap) cap) old items.length)
      respond (base + -0x4b752) (r 2 + -112) items.length
      ⟨base + -0x4b752, regs, m⟩ := by
    exact (VerifySequencePool.growAt early small.le bound (n := 0) (by decide) _ _).1
  obtain ⟨array, t, calls, fresh, grown⟩ :=
    StackCopy.returns_nullGrowth (env.inputs site) src alloc
      (fun _ _ _ req => ⟨_, VerifySequencePool.atDelete req.2.1, rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩)
  have fixed : array = headers (2 * items.length) := by
    obtain ⟨_, _, _, ⟨_, via, _⟩, _⟩ := calls
    exact (VerifySequencePool.largerAddress via small.le).1
  subst array
  obtain ⟨u, tail, ready, result⟩ := env.resumeNull site calls grown
  have image := tail.mapped (calls.mapped env.image env.exec env.code) env.exec.2
  obtain ⟨v, run, pc, held, flag, same⟩ := ready.check small.le image env.exec
  rw [ite_eq_right small.ne] at pc
  exact ⟨v, ⟨regs, t, path, site, calls, tail.trans run⟩, fresh, pc,
    held, flag, same.symm ▸ result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Full
