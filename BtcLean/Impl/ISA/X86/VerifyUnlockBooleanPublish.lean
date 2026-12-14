import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanCopy

/-!
  # x86-64 EQUALVERIFY reaches the live comparison test

  The real length determines the end of the result vector. The
  third header is counted even for a null, zero-length vector.

  Checked claims:
  * The selected copy leaves unrelated reads intact.
  * The linked caller publishes the result and reaches +18043
    with R13B still encoding the 32-bit comparison.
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

/-- The copy can only change the third slot and the retired digest address. -/
theorem copiedReads (array : Word) (yes : Bool) (m : Memory)
    (slot : DisjointRead (array + 48) 24 a n) (buf : DisjointRead (payload 2) 1 a n) :
    readLE (copiedBoolean m array yes) a n = readLE m a n := by
  unfold copiedBoolean shortCopy
  split
  · cases yes
    · contradiction
    rw [show booleanPtr true = payload 2 from rfl, buf.read_store]
    exact Eval.Payload.sparePrepared_frame _ _ _ _ _ _ slot
  exact Eval.Payload.sparePrepared_frame _ _ _ _ _ _ slot

/-- The two end stores have committed the short copy. -/
def placedBoolean (m : Memory) (array : Word) (yes : Bool) : Memory :=
  published (copiedBoolean m array yes) (array + 48) (booleanPtr yes)
    (sp + 1984#64) yes.toNat

/-- Both Boolean encodings pass the actual EQUALVERIFY opcode test.
The next instruction tests the original comparison byte. -/
theorem BooleanReady.publish (h : BooleanReady yes array w alloc)
    (static : BooleanData alloc.mem) (storage : array = headers 4)
    (write : UserSpan permissions.writable (array + 48) 24)
    (payloadWrite : yes = true → UserSpan permissions.writable (payload 2) 1)
    (arg : readLE alloc.mem (sp + 160#64) 8 = sp + 1984#64)
    (head : readLE alloc.mem (sp + 1984#64 + 8) 8 = array + 48)
    (opcode : readLE alloc.mem (sp + 180#64) 4 = 136) :
    ∃ s, CheckedTrace permissions alloc s ∧ s.pc = coreAMD64EvalScriptBase + 18043 ∧
      s.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) s.regs ∧
      (s.regs 13).truncate 8 = (if yes then 1 else 0) ∧
      s.mem = placedBoolean alloc.mem array yes := by
  obtain ⟨t, via, pc, tls, regs, bit, slot, ptr, len, mem⟩ :=
    h.copy static storage write payloadWrite
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped (Eval.preserve via h.code ex) 18008 35
  have run := region_span ex (by decide +kernel : 18008 + 35 ≤ coreAMD64EvalScript.size)
  rw [← publish_eq] at code run
  have keep (a n) (slot : DisjointRead (headers 4 + 48) 24 a n)
      (buf : DisjointRead (payload 2) 1 a n) : readLE t.mem a n = readLE alloc.mem a n := by
    rw [mem]
    exact copiedReads _ _ _ (storage.symm ▸ slot) buf
  have path := Eval.Equal.publish (f := t.flags) (fs := t.fsBase) code rfl run regs.2.1
    slot ptr len ((keep _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans arg)
    ((keep _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans head)
    ((keep _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans opcode)
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    write (by rw [storage]; exact separate (by decide) (by decide) (by decide))
    (by rw [storage]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 18008#64 + 0 = t.pc from pc.symm] at path
  obtain ⟨_, s, trace, step, fs, top, base, script, val, update⟩ := path
  refine ⟨s, via.trans trace, step, fs.trans tls, ⟨top.trans regs.1, base,
    script.trans regs.2.2⟩, by rw [val, bit, h.bit], ?_⟩
  rw [update, mem]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
