import BtcLean.Impl.ISA.X86.EvalPayloadFullHelper

/-!
  # Relocating the full x86-64 stack and returning to EvalScript

  After two allocations the helper writes the new payload and relocates
  the existing headers. The old storage leaves the live set when the
  checked path reaches sized delete, before the helper's actual RET.

  Checked claims:
  * The checked helper call doubles capacity and appends the exact bytes.
  * The release names the original array and its entire byte length.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays afterMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs canary stack old array ptr buf a : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n d cap k : Nat}
  {s t u : State} {response : State → Option State}

variable {script : Word}

/-- The reached growth helper allocates and relocates, releases the old
array, checks the frame and executes the decoded return instruction. -/
def FullCalls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn low old array buf ptr : Word) (d n : Nat) (s t : State) : Prop :=
  let base := bias + coreAMD64StackCopyBase
  let sp := low + 16
  ∃ moved back before,
    StackCopy.ViaGrowth p (beforeMove live old d) response base fn sp buf array ptr
      d n s moved ∧ moved.pc = base + 333 ∧
    StackCopy.ViaRelease p (afterMove live array ptr d n) response base sp old d moved back ∧
    CheckedTrace p back before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t

/-- The linked full-stack call allocates a doubled array and an exact
payload copy. All preceding stack headers move to the same positions
in the new array and the original array may be overwritten on release. -/
theorem FullInputs.insert
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes)
    (runtime : FullRuntime p live response bias fn sp low fs stack old buf d bytes.length s)
    (same : s.mem = m) (path : CheckedTrace p s t)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack (s.regs 12)
      (spareSlot old d) m t) :
    ∃ array ptr u,
      FullCalls p live response bias fn low old array buf ptr d bytes.length t u ∧
      DataAllocation (beforeMove live old d) p array (48 * d) ∧
      DataAllocation (bothArrays live old array d) p ptr bytes.length ∧
      Span (fun x => ¬afterMove live array ptr d bytes.length x) old (24 * d) ∧
      StackCopy.Appended live t.regs (low + 16) fs old array ptr d t.mem bytes u := by
  have setup := env.helper same path call
  have payload := env.payload call
  have src : Span live buf bytes.length := by
    simpa using env.source.2.1.field 0 bytes.length (by simpa using env.size.2.2)
  have gap : DisjointRead (low + 16) 112 buf bytes.length :=
    (Output.narrow env.source.2.2.1.flip env.size.2.2).flip.storeField 16 112 (by decide)
  obtain ⟨grow, release⟩ := runtime t path (same ▸ call)
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  have site := call.1
  have thread := call.2.1
  dsimp only at site thread setup payload grow release
  rw [Eval.Copy.copyLocation] at site
  subst pc seg
  obtain ⟨array, ptr, moved, back, via, here, slots, data, free, deleted,
      before, u, trace, ret, step, post⟩ :=
    StackCopy.returns_growth (f := flags) setup payload src env.source.1 gap
      env.size.1 env.size.2.1 grow release
  exact ⟨array, ptr, u, ⟨moved, back, before, via, here, deleted, trace, ret, step⟩,
    slots, data, free, post⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
