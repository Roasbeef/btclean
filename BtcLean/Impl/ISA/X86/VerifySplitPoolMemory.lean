import BtcLean.Impl.ISA.Core.SplitScript
import BtcLean.Impl.ISA.X86.VerifySequencePool

/-!
  # An initialized x86-64 caller for two nonempty scripts

  Install the selected scriptSig in the separate page below
  scriptPubKey. The verifier code, loader, execution stack and
  the zero counter are inherited from the sequence pool.

  Checked claims:
  * Initial guard loads, saved caller state and the resolved
    import retain their original values.
  * Both interpreter invocations have the same loaded runtime.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SplitScript (src install apart)
open BtcLean.Impl.ISA.Core.SequencePool (reader headers payload Earlier reader_fresh)
open VerifyWitness (sp low)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable [supplied : Core.CallerMemory (BitVec 64)]

variable {s t u : State} {m : Memory} {buf old ptr stop : Word} {n : Nat}
  {sig pk bytes : List UInt8} {token : Script.Token}

/-- The original register file points to the two separate script
objects, at 0x2000 for scriptSig and 0x3000 for scriptPubKey. -/
def memory (sig pk : List UInt8) : Memory :=
  install (SequencePool.memory pk) sig

private theorem guarded {a : Word} (away : DisjointRead 0x2000 4096 a 1)
    (guard : Guard permissions (SequencePool.memory pk) sp (registers 9) a) :
    Guard permissions (memory sig pk) sp (registers 9) a := by
  refine ⟨guard.1, guard.2.1, ?_⟩
  rw [memory, Core.SplitScript.frame _ _ _ _ away]
  exact guard.2.2

variable (small : pk.length ≤ 10000)

include small

/-- The verifier, interpreter and guard constants remain loaded
after installation of scriptSig. -/
theorem context : Context permissions (memory sig pk) 0 sp 0x6000 (registers 9) 0xc0ffee := by
  have h := SequencePool.context small
  have same := Core.SplitScript.frame (SequencePool.memory pk) sig
  exact { h with
    text := same.mapped (apart (by decide +kernel)) h.text
    value := (same _ _ (apart (by decide))).trans h.value
    interp := same.mapped (apart (by decide +kernel)) h.interp
    zero := guarded (apart (by decide)) h.zero
    one := guarded (apart (by decide)) h.one
    no := guarded (apart (by decide)) h.no
    yes := guarded (apart (by decide)) h.yes }

/-- The witness guard and the original caller link at 0x28008 are unchanged. -/
theorem original :
    WitnessReady permissions (memory sig pk) 0 sp ∧
    Link permissions (memory sig pk) sp (registers 9) 0x5000 := by
  have same := Core.SplitScript.frame (SequencePool.memory pk) sig
  have init := SequencePool.ready small
  have ret := SequencePool.incoming small
  refine ⟨⟨init.1, ?_, init.2.2⟩,
    ⟨ret.1, ret.2.1, (same _ _ (apart (by decide))).trans ret.2.2.1, ret.2.2.2⟩⟩
  rw [memory, same _ _ (apart (by decide))]
  exact init.2.1

/-- The copy helper and allocator remain loaded outside the new script page. -/
theorem resources : Eval.Copy.Resources permissions live (memory sig pk)
    (coreAMD64EvalScriptBase + 1094) sp low (sp + 1984) 0x6000 0xc0ffee := by
  have h := SequencePool.resources small
  have same := Core.SplitScript.frame (SequencePool.memory pk) sig
  exact { h with
    code := ⟨h.code.span, h.code.apart, same.mapped (apart (by decide +kernel)) h.code.mapped⟩
    alloc := ⟨h.alloc.span, h.alloc.apart, same.mapped (apart (by decide +kernel)) h.alloc.mapped⟩
    key := ⟨h.key.1, h.key.2.1, (same _ _ (apart (by decide))).trans h.key.2.2.1, h.key.2.2.2⟩ }

/-- The initial count of payload allocations is zero and the bulk
copy import still resolves to the same external address. -/
theorem supply : Supply (memory sig pk) 0 := by
  obtain ⟨idx, mapped, exec, access, slot, canonical⟩ := SequencePool.supply small
  have same := Core.SplitScript.frame (SequencePool.memory pk) sig
  refine ⟨?_, same.mapped (apart (by decide +kernel)) mapped, exec, access,
    (same _ _ (apart (by decide))).trans slot, canonical⟩
  rw [issued, memory, same _ _ (apart (by decide))]
  exact idx

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Split
