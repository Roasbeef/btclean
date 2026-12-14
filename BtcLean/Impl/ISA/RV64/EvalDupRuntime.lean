import BtcLean.Impl.ISA.RV64.EvalDupFinish

/-!
  # The RV64 services used by OP_DUP

  Checked claims:
  * The checked interpreter path preserves live executable images
    through the final release.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

open Payload.Sequence (retainedSpan)
open StackCopy (beforeMove bothArrays afterMove)

variable {dest addr : Word} {heap : Memory}

open Payload.Sequence (Store installed retained retainedCaller)
variable {v : State}

/-- From interpreter entry to the response to sized delete, the
trace records the temporary copy, the linked growth call and the
release of the very same allocation. -/
def Run (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp slot buf dest addr : Word) (bytes : List UInt8) (s v : State) : Prop :=
  ∃ ptr t u, Invoke p live response base fn sp slot buf ptr bytes s t ∧
    Payload.Full.Calls p (retain live [(buf, bytes)] ptr bytes.length) response
      base fn sp slot dest ptr addr 1 bytes.length t u ∧
    ViaDelete p (retained live sp [(buf, bytes), (addr, bytes)] dest 2) response
      base sp ptr bytes.length u v

/-- Executable images outside the retired helper frame stay loaded
through the response to the temporary delete. -/
theorem Run.mapped {code : Array (BitVec 8)} {a : Word}
    (path : Run p live response base fn sp slot buf dest addr bytes s v)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) (low : DisjointRead (sp + -112) 112 a code.size) :
    Text.Mapped a code v.mem := by
  obtain ⟨_, _, _, start, calls, _, request, _, back⟩ := path
  have initial := start.mapped image ex span
  have endAt := calls.mapped initial ex (retainedSpan span)
  exact back.2.2.mapped (retainedCaller _ _ _ span low) (request.1.mapped endAt ex.2)

/-- The services act on the reached temporary allocation, copy,
growth and deletion requests. They supply no script result. -/
structure Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp slot buf : Word) (bytes : List UInt8) (s : State) : Prop where
  /-- The handler requests a temporary as large as the inherited item. -/
  alloc : ∀ h, CheckedTrace p s h → h.pc = base + 4600 →
    Allocate p (protect live [(buf, bytes)] slot 1) response base sp bytes.length h
  /-- Larger payloads use the resolved memmove import. -/
  move : 1 < bytes.length →
    Memmove.Runtime p (protect live [(buf, bytes)] slot 1) fn response
  /-- The growth helper takes the temporary as its source. -/
  insert : ∀ ptr t, Invoke p live response base fn sp slot buf ptr bytes s t →
    Payload.AppendRuntime p (retain live [(buf, bytes)] ptr bytes.length)
      response base fn sp slot ptr bytes.length t
  /-- The temporary is retired only after the new array owns both items. -/
  free : ∀ ptr t dest addr u, Invoke p live response base fn sp slot buf ptr bytes s t →
    Payload.Full.Calls p (retain live [(buf, bytes)] ptr bytes.length) response
      base fn sp slot dest ptr addr 1 bytes.length t u →
    Store p live u.mem (s.regs 10) [(buf, bytes), (addr, bytes)] dest 2 ptr bytes.length →
    Releases p (retained live sp [(buf, bytes), (addr, bytes)] dest 2) response
      base sp ptr bytes.length u

end BtcLean.Impl.ISA.RV64.Eval.Dup
