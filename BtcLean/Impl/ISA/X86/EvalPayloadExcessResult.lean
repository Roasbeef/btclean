import BtcLean.Impl.ISA.X86.EvalPayloadExcessStable

/-!
  # State returned after the first excess x86-64 push

  The 1,001st item is already on the stack. The reader has
  advanced but the interpreter has not incremented its opcode
  position. A caller can clear the error slot in a comparison of
  other live reads, recovering the usual frame relation.

  Checked claims:
  * A present status beyond the helper frame reads seven.
  * Masking the optional error slot exposes the ordinary caller frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open GetOp (deletePC)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State} {script : Word}

namespace Excess

open Sequence

variable {cursor : Word} {bytes : List UInt8}

/-- The false interpreter return retains the array, all 1,001
payloads, the first excess position and the exact byte cursor. -/
structure Failed (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp low fs err ret array : Word) (count : Nat) (items : Items) (cursor : Word)
    (m : Memory) (t : State) : Prop where
  /-- Execution returned to the caller's saved address. -/
  pc : t.pc = ret
  /-- The thread base survived the linked return. -/
  tls : t.fsBase = fs
  /-- The original nonvolatile registers and stack pointer were restored. -/
  restored : GetOp.Restored r t.regs
  /-- The interpreter returned false. -/
  no : t.regs 0 = 0
  /-- Exactly one item exceeds the stack limit. -/
  depth : items.length = 1001
  /-- The allocated slots still include every occupied entry. -/
  fits : items.length ≤ count
  /-- The caller's vector records both ends. -/
  head : Output.Header t.mem (r 7) array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- All prior and new data are stored in their own allocations. -/
  stored : Appended p live t.mem array count items
  /-- The cursor advanced past the first excess push. -/
  iter : readLE t.mem (sp + 184#64) 8 = cursor
  /-- Exactly a thousand pushes finished before this iteration failed. -/
  position : (readLE t.mem (sp + 108#64) 4).truncate 32 = 1000
  /-- Pushes do not count towards the operation count limit. -/
  ops : (readLE t.mem (sp + 100#64) 4).truncate 32 = 0
  /-- The optional error persists outside the retired helper frame. -/
  reported : (err ≠ 0 → DisjointRead (low + 16) 120 err 4) → report t.mem err = t.mem
  /-- Clearing the status for comparison leaves the usual caller-visible writes. -/
  effects : Numeric.Effects live r low sp err m (reportSuccess t.mem err)
  /-- All live code stays mapped. -/
  mapped : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code m →
    UserSpan p.executable a code.size → Span live a code.size → Mapped a code t.mem

/-- A supplied status outside the retired scratch and link contains
SCRIPT_ERR_STACK_SIZE on return. -/
theorem Failed.status (failed : Failed p live r sp low fs err ret array count items cursor m t)
    (nz : err ≠ 0) (away : DisjointRead (low + 16) 120 err 4) :
    (readLE t.mem err 4).truncate 32 = 7 := by
  rw [← failed.reported (fun _ => away), report, ite_eq_right nz, Btcd.RiscV.readLE_store32]
  rfl

private theorem masked (same : ∀ i, i < n →
    out (a + word i) = report heap err (a + word i)) :
    readLE (reportSuccess out err) a n = readLE (reportSuccess heap err) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun i hi => same i (by omega))]
    have eq := same n (by omega)
    unfold word at eq
    by_cases empty : err = 0 <;>
      simp only [reportSuccess, empty, ↓reduceIte, storeLE, eq, report]
    split <;> rfl

/-- Outside the private interpreter frame, helper area and stack,
the error slot is the only difference from the usual output writes. -/
theorem Stable.effects (stable : Stable live low sp array count items err heap out)
    (frame : Frame p live r m low sp fs err ret stop heap)
    (top : sp = low + 136) : Numeric.Effects live r low sp err m (reportSuccess out err) := by
  intro a j span gap parent away
  have held := callerSpan array count items span (gap.storeField 16 112 (by decide))
  rw [masked (fun i hi => stable.byte held (linkAway top gap) hi)]
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ j := hi
  have eq := frame.prior _ _ ⟨span.field i 1 fits, gap.field i 1 fits, away.field i 1 fits⟩
    (parent.field i 1 fits)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end Excess

end BtcLean.Impl.ISA.X86.Eval.Payload
