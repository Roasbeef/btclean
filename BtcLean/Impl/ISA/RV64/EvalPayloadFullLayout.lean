import BtcLean.Impl.ISA.RV64.EvalPayloadSpare
import BtcLean.Impl.ISA.RV64.StackCopyGrowth

/-!
  # RV64 insertion into a full stack

  A full vector needs a new backing array. The helper inputs refer
  to the current interpreter state, before the dispatch instructions.
  The linked call must supply the corresponding register values.

  Checked claims:
  * The current end is the insertion point, even for the 1001st item.
  * The helper receives the actual caller's stack and source vector.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Full

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)
open Spare (Held Ready)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp guard canary old array buf ptr a : Word} {m heap out : Memory}
  {s t u v : State} {r regs rs : Nat → Word} {d n k cap : Nat} {bytes : List UInt8}
  {op : UInt8} {token : Script.Token} {tail rest : List UInt8}

/-- The incoming values used by the helper's memory and ABI
preconditions depend only on the caller and the current depth. -/
def arguments (base : Word) (r : Nat → Word) (old : Word) (d : Nat) : Nat → Word
  | 1 => base + 1376
  | 10 => r 9
  | 11 => old + word (24 * d)
  | 12 => r 2 + 312
  | j => r j

/-- The caller owns a full, nonempty stack and a reader allocation.
Its temporary area below the interpreter frame can hold the helper. -/
structure Layout (p : Permissions) (live : Word → Prop) (m : Memory)
    (base guard canary : Word) (r : Nat → Word) (old buf : Word)
    (d cap : Nat) (bytes : List UInt8) : Prop where
  /-- The interpreter image is loaded and executable. -/
  image : Text.Mapped base coreRV64EvalScript m
  /-- Every instruction fetch in the interpreter is allowed. -/
  exec : TextAccess p base coreRV64EvalScript.size
  /-- The code stays live during the runtime calls. -/
  code : Span live base coreRV64EvalScript.size
  /-- The stack helper's existing input contract holds for the caller's fields. -/
  growth : StackCopy.GrowthInputs p live m (arguments base r old d)
    (base + -0x4b752) (r 2 + -112) guard canary old d
  /-- The interpreter needs the reciprocal again after the helper returns. -/
  constant : Span live (base + 0x2ab478#64) 8
  /-- Publishing the new stack leaves the reciprocal intact. -/
  table : DisjointRead (r 9) 24 (base + 0x2ab478#64) 8
  /-- The caller's entire interpreter frame stays live. -/
  frame : Span live (r 2) 1744
  /-- The interpreter can read its local variables. -/
  access : Span p.readable (r 2) 1744
  /-- The saved references point into the same frame. -/
  refs : References m (r 2)
  /-- The stack is separate from the caller's frame. -/
  outside : DisjointRead (r 9) 24 (r 2) 1744
  /-- The MINIMALDATA bit is off. -/
  off : readLE m (r 2 + 112) 8 = 0
  /-- The alternate stack has no backing allocation. -/
  alt : readLE m (r 2 + 336) 8 = 0
  /-- The alternate stack is empty. -/
  last : readLE m (r 2 + 344) 8 = 0
  /-- The full reader allocation remains live. -/
  source : Span live buf cap
  /-- The reader remains outside the helper's frame. -/
  low : DisjointRead (r 2 + -112) 112 buf cap
  /-- Updating the stack does not touch the reader's data. -/
  separate : DisjointRead (r 9) 24 buf cap
  /-- The interpreter can read the occupied part of the buffer. -/
  readable : Span p.readable buf bytes.length
  /-- The occupied part fits inside the allocation. -/
  fits : bytes.length ≤ cap
  /-- The current token uses the reader's original capacity. -/
  reader : Output.Holds m (r 2 + 312) buf (buf + word cap) bytes

/-- The linked call has set the return link, stack object, insertion
point and reader vector while preserving the interpreter registers. -/
def Called (base : Word) (r regs : Nat → Word) (old : Word) (d : Nat) : Prop :=
  regs 1 = base + 1376 ∧ regs 10 = r 9 ∧ regs 11 = old + word (24 * d) ∧
    regs 12 = r 2 + 312 ∧ Held r regs

/-- The checked call passes exactly the fields required by the
growth helper. All other registers are unconstrained by its inputs. -/
theorem Layout.inputs (env : Layout p live m base guard canary r old buf d cap bytes)
    (site : Called base r regs old d) :
    StackCopy.GrowthInputs p live m regs (base + -0x4b752) (r 2 + -112) guard canary old d := by
  obtain ⟨link, stack, endPtr, src, held⟩ := site
  have h := env.growth
  refine ⟨h.code, h.alloc, h.release, h.exec, h.entry, h.fetch,
    ⟨(held _ (by decide)).trans h.caller.1, ?_, h.caller.2.2⟩, h.frame, h.cell,
    ?_, h.inv, h.maximum, h.overflow, ?_, ?_, ⟨?_, endPtr⟩, h.array, h.depth⟩
  · rw [link]
    exact h.caller.2.1
  · rw [stack]
    exact h.key
  · rw [stack]
    exact h.stackVec
  · rw [stack, src]
    exact h.source
  · rw [stack]
    exact h.full.1

/-- The caller's stack pointer is aligned for its eight-byte fields. -/
theorem Layout.aligned (env : Layout p live m base guard canary r old buf d cap bytes) :
    (r 2).toNat % 8 = 0 := by
  have top : r 2 = (r 2 + -112) + 112 := env.growth.caller.1
  have aligned := env.growth.caller.2.2
  rw [top, BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

end BtcLean.Impl.ISA.RV64.Eval.Payload.Full
