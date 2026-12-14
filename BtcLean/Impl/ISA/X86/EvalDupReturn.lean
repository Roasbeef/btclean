import BtcLean.Impl.ISA.X86.EvalDupResult

/-!
  # Core's x86-64 OP_DUP interpreter return

  Starting a fresh script clears the read position but retains
  the stack. The only opcode takes its source from the old slot
  and leaves a full two-item array.

  Checked claims:
  * The actual interpreter RET restores the caller and returns true.
  * The two vectors have separate storage and the same bytes.
  * The caller observes the stated status, record and frame effects.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

open Payload (Inputs Appended)
open Payload.Split (Prior)
open StackItems (withItems)

/-- Each checked path to the dispatch target has the required
allocation, transfer and release services. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf : Word) (bytes : List UInt8) (s : State) : Prop :=
  ∀ h, CheckedTrace p s h → h.pc = site bias →
    HandlerRuntime p (withItems live [(buf, bytes)]) response bias fn sp low fs stack old buf
      bytes.length h

/-- The script's first token leads to OP_DUP and both copies on
the same execution before control returns to the loop. -/
def Calls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf array fresh : Word) (bytes : List UInt8)
    (s t : State) : Prop :=
  ∃ h, CheckedTrace p s h ∧ h.pc = site bias ∧
    HandlerCalls p (withItems live [(buf, bytes)]) response bias fn sp low fs stack old buf
      array fresh bytes.length h t

/-- With a full stack of one item, the locking script OP_DUP
returns from the linked interpreter with exactly two copies.
Both allocations and the complete header array belong to the caller. -/
theorem returns_dup
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop [0x76])
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data 1)
    (prior : Prior p live m r low err old 1 [(buf, bytes)])
    (bound : bytes.length ≤ 520)
    (table : Mapped (bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch m)
    (apart : Numeric.SeparateData r sp err (bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch.size)
    (child : DisjointRead (sp - 96) 96 (bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64 + 156#64) 4)
    (runtime : Runtime p live response bias fn sp low fs (r 7) old buf bytes
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩) :
    ∃ array fresh t, Calls p live response bias fn sp low fs (r 7) old buf array fresh
        bytes ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ t ∧
      Returns p t (Payload.Sequence.Success p live r sp low fs err ret array 2
        [(buf, bytes), (fresh, bytes)] m) := by
  obtain ⟨_, s, trace, entry⟩ := enter (f := f) prog table apart child read
  obtain ⟨ready, away⟩ := source prog env prior bound trace entry
  obtain ⟨pc, tls, regs, frame, after, cursor, last, _, balanced, _⟩ := entry
  have start : (⟨site bias, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
    rw [site, ← pc, ← tls]
  obtain ⟨array, fresh, t, calls, space, pair, kept, here, thread, held⟩ :=
    handlerToDepth (f := s.flags) ready away regs.1 regs.2.1 frame.alt frame.last
      (by rw [start]; exact runtime s trace pc)
  rw [start] at calls
  refine ⟨array, fresh, t, ⟨s, trace, pc, calls⟩, ?_⟩
  have same := ready.slot kept
  have final : readLE t.mem (sp + 184#64) 8 = readLE t.mem (sp + 144#64) 8 := by
    rw [same _ _ (by decide) (by decide), same (144#64) _ (by decide) (by decide), cursor, last]
  have depth : (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 := by
    rw [same _ _ (by decide) (by decide), balanced]
  have branch : (⟨bias + coreAMD64EvalScriptBase + 723, t.regs, t.flags, t.mem, fs⟩ : State) = t :=
    by rw [← here, ← thread]
  have done := returns_balanced (f := t.flags) (ready.exit kept frame) held.1 held.2.1 final depth
  rw [branch] at done
  obtain ⟨before, result, path, dec, step, addr, seg, abi, success, memory⟩ := done
  obtain ⟨head, stored⟩ := pair.stored space prior env.reserved
  refine ⟨before, result, path, dec, step, addr, seg, abi, success, ?_, le_rfl, ?_, ?_, ?_⟩
  · rw [memory]
    exact head
  · rw [memory]
    exact stored
  · rw [memory]
    exact kept.returned after env.copy.depth
  intro a code image ex span
  exact preserve (path.tail step)
    (ready.imageAfter kept (preserve trace image ex) ex (StackItems.prior _ span)) ex

end BtcLean.Impl.ISA.X86.Eval.Dup
