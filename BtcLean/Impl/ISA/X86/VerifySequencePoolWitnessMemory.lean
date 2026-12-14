import BtcLean.Impl.ISA.Core.SequenceWitness
import BtcLean.Impl.ISA.X86.VerifySequencePool

/-!
  # A represented witness header in the x86-64 Core caller

  Set RCX to 0x801 and install just the witness emptiness projection.
  The same RDX points to its two readable cursors. The linked images,
  stack frames, script bytes, status word and allocator are unchanged.

  Checked claims:
  * All called verifier and reader images retain their original mappings.
  * Both script objects and the external script range survive the three stores.
  * Stack-copy and loader resources hold with the new header.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequenceWitness (install cursors flags apart)
open VerifyWitness (sp low)
open Verify.SequencePool (permissions live respond move data)

set_option maxRecDepth 32768

variable {bytes : List UInt8} {empty : Bool}

/-- The flags register enables only P2SH and WITNESS. -/
def registers (j : Nat) : Word :=
  if j = 1 then 0x801 else SequencePool.registers j

/-- The selected witness contributes only its emptiness bit. -/
def memory (bytes : List UInt8) (empty : Bool) : Memory :=
  install (SequencePool.memory bytes) empty

private theorem guarded {a : Word}
    (away : DisjointRead Core.SequenceWitness.address 24 a 1)
    (guard : Guard permissions (SequencePool.memory bytes) sp (registers 9) a) :
    Guard permissions (memory bytes empty) sp (registers 9) a := by
  refine ⟨guard.1, guard.2.1, ?_⟩
  rw [memory, Core.SequenceWitness.frame _ _ _ _ away]
  exact guard.2.2

variable (small : bytes.length ≤ 10000)

include small

/-- The verifier prefix, interpreter, guards and TLS survive the header writes. -/
theorem context : Context permissions (memory bytes empty) 0 sp 0x6000 (registers 9) 0xc0ffee := by
  have h := SequencePool.context small
  have same := Core.SequenceWitness.frame (SequencePool.memory bytes) empty
  exact { h with
    text := same.mapped (apart (by decide +kernel)) h.text
    value := (same _ _ (apart (by decide))).trans h.value
    interp := same.mapped (apart (by decide +kernel)) h.interp
    zero := guarded (apart (by decide)) h.zero
    one := guarded (apart (by decide)) h.one
    no := guarded (apart (by decide)) h.no
    yes := guarded (apart (by decide)) h.yes }

/-- The initialized witness guard, caller link and empty script still read back. -/
theorem original :
    WitnessReady permissions (memory bytes empty) 0 sp ∧
    Link permissions (memory bytes empty) sp (registers 9) 0x5000 ∧
    EmptyScript permissions (memory bytes empty) sp (registers 9) (registers 7) := by
  have same := Core.SequenceWitness.frame (SequencePool.memory bytes) empty
  have init := SequencePool.ready small
  have ret := SequencePool.incoming small
  have sig := SequencePool.empty small
  refine ⟨⟨init.1, ?_, init.2.2⟩,
    ⟨ret.1, ret.2.1, (same _ _ (apart (by decide))).trans ret.2.2.1, ret.2.2.2⟩,
    ⟨sig.1.1, sig.1.2.1, ?_⟩, sig.2⟩
  · rw [memory, same _ _ (apart (by decide))]
    exact init.2.1
  rw [memory, same _ _ (apart (by decide))]
  exact sig.1.2.2

/-- The external prevector and the original locking bytes remain represented. -/
theorem locking : Locking permissions (memory bytes empty) coreAMD64EvalScriptBase sp
    (registers 9) 0x6000 (registers 6) data (data + word bytes.length) bytes := by
  have h := SequencePool.locking small
  have same := Core.SequenceWitness.frame (SequencePool.memory bytes) empty
  have loc : data.toNat = 0x10000 := rfl
  have ok : DisjointRead Core.SequenceWitness.address 24 data bytes.length := apart (by omega)
  exact { h with
    storage := h.storage.after same (apart (by decide))
    view := h.view.after fun _ i => same.byte ok i
    reader := { h.reader with code := same.mapped (apart (by decide +kernel)) h.reader.code } }

/-- The linked copy helper, allocator and canary retain their original values. -/
theorem resources : Eval.Copy.Resources permissions live (memory bytes empty)
    (coreAMD64EvalScriptBase + 1094) sp low (sp + 1984) 0x6000 0xc0ffee := by
  have h := SequencePool.resources small
  have same := Core.SequenceWitness.frame (SequencePool.memory bytes) empty
  exact { h with
    code := ⟨h.code.span, h.code.apart, same.mapped (apart (by decide +kernel)) h.code.mapped⟩
    alloc := ⟨h.alloc.span, h.alloc.apart, same.mapped (apart (by decide +kernel)) h.alloc.mapped⟩
    key := ⟨h.key.1, h.key.2.1, (same _ _ (apart (by decide))).trans h.key.2.2.1, h.key.2.2.2⟩ }

/-- Both fixtures begin at payload slot zero with the same resolved memmove import. -/
theorem supply : Supply (memory bytes empty) 0 := by
  obtain ⟨idx, mapped, exec, access, slot, canonical⟩ := SequencePool.supply small
  have same := Core.SequenceWitness.frame (SequencePool.memory bytes) empty
  refine ⟨?_, same.mapped (apart (by decide +kernel)) mapped, exec, access,
    (same _ _ (apart (by decide))).trans slot, canonical⟩
  rw [issued, memory, same _ _ (apart (by decide))]
  exact idx

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Witness
