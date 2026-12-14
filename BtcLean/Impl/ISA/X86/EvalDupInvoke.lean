import BtcLean.Impl.ISA.X86.EvalDupFilled

/-!
  # From the inherited slot to the x86-64 growth helper

  The temporary becomes the actual argument of the linked vector
  growth helper. Both the original allocation and the temporary
  remain protected up to the checked CALL.

  Checked claims:
  * The first allocation and conditional transfer reach the growth
    helper with the original full stack and an exact payload copy.
  * The helper's link and caller registers match EvalScript.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

/-- The reached full-stack call carries both the old end and
the temporary vector address, with the physical return word. -/
def AtGrowth (bias sp fs stack script old : Word) (t : State) : Prop :=
  t.pc = bias + coreAMD64StackCopyBase ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
    t.regs 5 = sp + 1840 ∧ t.regs 12 = script ∧ t.regs 7 = stack ∧
    t.regs 6 = old + 24 ∧ t.regs 2 = sp + 736#64 ∧
    readLE t.mem (sp - 8) 8 = site bias + 219

private theorem growthPC (bias : Word) :
    site bias + -429472 = bias + coreAMD64StackCopyBase := by
  rw [site, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem retains {length : Nat} (depth : sp = low + 136)
    (free : DisjointRead (low + 16) 120 ptr length)
    (away : DisjointRead (sp + 736#64) 24 ptr length)
    (write : out = storeLE 8 (storeLE 8 m (sp + 744#64) (ptr + word length))
      (sp - 8) (site bias + 219))
    (i : Nat) (hi : i < length) : out (ptr + word i) = m (ptr + word i) := by
  have gap := away.storeField 8 8 (by decide)
  rw [show sp + 736#64 + word 8 = sp + 744#64 by rw [BitVec.add_assoc]; rfl] at gap
  have scratch := (linkGap depth free).field i 1 (by omega)
  have field := gap.field i 1 (by omega)
  have same : readLE out (ptr + word i) 1 = readLE m (ptr + word i) 1 := by
    rw [write, scratch.read_store, field.read_store]
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The header update and growth call preserve the allocated
bytes and present the actual temporary as the helper source. -/
theorem invoke (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (runtime : Allocator p live response bias sp old bytes.length
      ⟨site bias, r, f, m, fs⟩ count)
    (library : Library p live response bias fn sp low old bytes.length m count) :
    ∃ ptr t,
      ViaTemporary p live response bias fn sp old buf ptr bytes.length
        ⟨site bias, r, f, m, fs⟩ t count ∧
      DataAllocation (beforeMove live old count) p ptr bytes.length ∧
      AtGrowth bias sp fs stack (r 12) (lastSlot old count) t ∧ Before live sp old m t.mem count ∧
      Output.Holds t.mem (sp + 736#64) ptr (ptr + word bytes.length) bytes := by
  obtain ⟨ptr, mid, path, alloc, ready, keep, head, copy⟩ :=
    fill env top bp runtime library
  have target : (site bias + -429472).toNat < 2 ^ 47 := by
    rw [growthPC, ← Eval.Copy.copyLocation,
      ← BitVec.add_zero (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)]
    exact (env.caller.exec.2 0 (by decide +kernel)).1
  have text : Span live (site bias) handler.size := by
    rw [handler_eq]
    exact region_span env.text (show 6656 + 258 ≤ coreAMD64EvalScript.size by decide +kernel)
  have image := env.mapped keep env.code.1 env.code.2.1 text
  obtain ⟨_, t, run, pc, tls, rsp, fp, obj, dst, last, src, state⟩ :=
    growCall image ready env.frame.1 env.frame.2.1 env.link.2.1 (env.stackAt keep).1 target
      env.code.2.1
  rw [growthPC] at pc
  refine ⟨ptr, t, path.append run, alloc, ⟨pc, tls, rsp, fp, obj, dst, last, src, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [state]
    exact Scan.read_eight ..
  · intro a k span gap safe
    have field := safe.storeField 8 8 (by decide)
    rw [show sp + 736#64 + word 8 = sp + 744#64 by rw [BitVec.add_assoc]; rfl] at field
    rw [state, gap.read_store, field.read_store]
    exact keep a k span gap safe
  · rw [state]
    exact (published head).after fun i hi =>
      (((spareLink sp).field 736 24 (by decide)).field i 8 hi).read_store ..
  · intro i hi
    have scratch := alloc.apart (env.caller.frame.mono fun _ h => .inl h)
    have away := alloc.apart (env.temporary.1.mono fun _ h => .inl h)
    exact (retains env.caller.depth scratch.flip away.flip state i hi).trans (copy i hi)

end BtcLean.Impl.ISA.X86.Eval.Dup
