import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanAllocated
import BtcLean.Impl.ISA.X86.EvalEqualPublish

/-!
  # The actual x86-64 EQUALVERIFY Boolean copy

  An empty selected vector follows the same header initialization
  as the singleton. Only the singleton reads the initialized byte.

  Checked claims:
  * The two paths reach +18008 with the original comparison bit
    and the corresponding zero- or one-byte copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Equal
open Eval.Payload (sparePrepared)

/-- The false vector has a null source pointer. -/
def booleanSource (yes : Bool) : Word := if yes then truthByte else 0

/-- The checked short copy follows the three spare header stores. -/
def copiedBoolean (m : Memory) (array : Word) (yes : Bool) : Memory :=
  let start := sparePrepared m (array + 48) (booleanPtr yes) yes.toNat
  Eval.Equal.shortCopy start (booleanSource yes) (booleanPtr yes) yes.toNat

/-- The observed global pointer and size select the copy or empty
branch at +18159, leaving the actual caller ready to publish. -/
theorem BooleanReady.copy (h : BooleanReady yes array w alloc)
    (static : BooleanData alloc.mem) (storage : array = headers 4)
    (write : UserSpan permissions.writable (array + 48) 24)
    (payloadWrite : yes = true → UserSpan permissions.writable (payload 2) 1) :
    ∃ t, CheckedTrace permissions alloc t ∧ t.pc = coreAMD64EvalScriptBase + 18008 ∧
      t.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) t.regs ∧
      t.regs 13 = alloc.regs 13 ∧ t.regs 3 = array + 48 ∧
      t.regs 1 = booleanPtr yes ∧ t.regs 14 = word yes.toNat ∧
      t.mem = copiedBoolean alloc.mem array yes := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped h.code 17955 39
  have run := region_span ex (by decide +kernel : 17955 + 39 ≤ coreAMD64EvalScript.size)
  rw [← init_eq] at code run
  have len : alloc.regs 15 = word yes.toNat := by rw [h.size]; cases yes <;> rfl
  have tiny : yes.toNat ≤ 1 := by cases yes <;> decide
  have body : Core.Output.Header alloc.mem (boolVector yes) (booleanSource yes)
      (booleanSource yes + word yes.toNat) (booleanSource yes + word yes.toNat) := by
    cases yes
    · exact static.2.1
    exact static.1.1
  have read : UserSpan permissions.readable (boolVector yes) 24 := by
    cases yes <;> exact readable (by decide)
  have apart : DisjointRead (array + 48) 24 (boolVector yes) 24 := by
    rw [storage]
    cases yes <;> exact separate (by decide) (by decide) (by decide)
  have path := prepareSlot (f := alloc.flags) (fs := alloc.fsBase) code rfl run
    h.dest h.next h.src len tiny body read write apart
  rw [show coreAMD64EvalScriptBase + 17955#64 + 0 = alloc.pc from h.pc.symm] at path
  obtain ⟨_, t, trace, site, tls, top, bp, script, bit, slot, arg, src, width, flag, mem⟩ :=
    path
  have inlineMap := region_mapped (Eval.preserve trace h.code ex) 18159 16
  have execute := region_span ex (by decide +kernel : 18159 + 16 ≤ coreAMD64EvalScript.size)
  rw [← inline_eq] at inlineMap execute
  have step := inlineCopy (fs := t.fsBase) inlineMap rfl execute arg src tiny (by
    intro one
    cases yes
    · contradiction
    exact ⟨readable (by decide), payloadWrite rfl⟩)
  rw [show coreAMD64EvalScriptBase + 18159#64 + 0 = t.pc from site.symm, ← flag] at step
  obtain ⟨_, v, path, pc, seg, rsp, rbp, r12, r13, dst, reg, n, copied⟩ := step
  refine ⟨v, trace.trans path, pc, seg.trans (tls.trans h.tls),
    ⟨rsp.trans (top.trans h.regs.1), rbp.trans (bp.trans h.regs.2.1),
      r12.trans (script.trans h.regs.2.2)⟩, r13.trans bit, dst.trans slot, reg, n.trans width, ?_⟩
  rw [copied, mem]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
