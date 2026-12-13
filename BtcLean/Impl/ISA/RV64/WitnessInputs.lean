import BtcLean.Impl.ISA.RV64.WitnessDecision
import BtcLean.Impl.ISA.RV64.WitnessCopied
import BtcLean.Impl.ISA.RV64.EvalSerialize

/-!
  # RV64 witness helper arguments at entry

  The caller supplies a separate version word, a vector with no
  previous allocation, and a represented script. The allocation call
  is reached only on a match.

  Checked claims:
  * A returning allocation preserves all pending arguments that live
    in saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

open BtcLean.Impl.ISA.TokenizerImages

variable {live : Word → Prop} {src : Word} {n : Nat}

/-- The entry images, stack, output slots and original script for a
call with no previous program allocation. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (base sp guard data stop : Word) (r : Nat → Word) (bytes : List UInt8) : Prop where
  /-- The helper is mapped separately from its own frame. -/
  code : Text.Mapped base coreRV64IsWitnessProgram m ∧
    DisjointRead sp 96 base coreRV64IsWitnessProgram.size
  /-- The linked operator new entry is executable and separate from both writes. -/
  alloc : Text.Mapped (base + 0x204cca) coreRV64OperatorNew m ∧
    TextAccess p (base + 0x204cca) coreRV64OperatorNew.size ∧
    DisjointRead sp 96 (base + 0x204cca) coreRV64OperatorNew.size ∧
    DisjointRead (r 11) 4 (base + 0x204cca) coreRV64OperatorNew.size
  /-- The guard pointer is readable before the version is written. -/
  cell : DataAccess p.readable (base + 0x6b1054#64) 8 ∧
    DisjointRead sp 96 (base + 0x6b1054#64) 8 ∧ readLE m (base + 0x6b1054#64) 8 = guard
  /-- Neither the stack nor the version word overwrites the guard. -/
  key : DisjointRead sp 96 guard 8 ∧ DisjointRead (r 11) 4 guard 8
  /-- The caller supplies a writable frame and aligned link. -/
  caller : Span p.writable sp 96 ∧ r 2 = sp + 96 ∧ r 1 &&& ~~~1 = r 1
  /-- The vector is unallocated and its fields survive both writes. -/
  empty : readLE m (r 12) 8 = 0 ∧ DisjointRead (r 12) 24 (r 11) 4
  /-- The version output is writable, live and distinct from the code and stack. -/
  version : DataAccess p.writable (r 11) 4 ∧ Span live (r 11) 4 ∧
    DisjointRead (r 11) 4 base coreRV64IsWitnessProgram.size ∧ DisjointRead (r 11) 4 sp 96
  /-- The output vector is readable, writable and protected across the call. -/
  dest : Destination p live base sp guard (r 12)
  /-- The original script has an inline or external representation. -/
  layout : Storage m (r 10) data bytes.length ∧ DataAccess p.readable (r 10 + 28) 4 ∧
    DataAccess p.readable (r 10) 8 ∧ DisjointRead sp 96 (r 10) 32 ∧
    DisjointRead (r 11) 4 (r 10) 32
  /-- The script remains available through allocation and the subsequent copy. -/
  script : ScriptRange m data stop bytes ∧ Span p.readable data bytes.length ∧
    Span live data bytes.length ∧ DisjointRead sp 96 data bytes.length ∧
    DisjointRead (r 11) 4 data bytes.length

/-- Operator new supplies fresh writable bytes when the linked helper
reaches its entry with a valid program length. The response must
respect the ABI and keep live bytes, including the original program. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (entry : State) : Prop :=
  ∀ s n, CheckedTrace p entry s → s.pc = base + 0x204cca →
    Text.Mapped s.pc coreRV64OperatorNew s.mem → TextAccess p s.pc coreRV64OperatorNew.size →
    s.regs 2 = sp → sp.toNat % 16 = 0 → s.regs 1 = base + 248 → s.regs 10 = word n →
    2 ≤ n → n ≤ 40 → ∃ t, response s = some t ∧ GetOp.Resumes live s t ∧
      Heap.Fresh live p.readable p.writable 0 0 (t.regs 10) n

/-- All pending program arguments are in registers protected by the
operator new calling convention. -/
theorem Pending.resume {s t : State} (h : Pending r s.regs sp guard src n)
    (ok : GetOp.Resumes live s t) : Pending r t.regs sp guard src n := by
  simpa (disch := decide) only [Pending, Live, ok.2.1] using h

end BtcLean.Impl.ISA.RV64.Verify.Witness
