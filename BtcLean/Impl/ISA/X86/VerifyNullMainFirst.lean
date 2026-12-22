import BtcLean.Impl.ISA.X86.VerifyStackBeforeNull
import BtcLean.Impl.ISA.X86.EvalInitialSlots

/-!
  # The x86-64 destructor skips a null first slot

  A null signature at the head of the active array owns no allocation.
  The loop advances to the second slot before selecting a payload.

  Checked claims:
  * Skipping the first slot preserves the whole memory and verdict.
  * The next header selects the actual key for the delete setup.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr stop address : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {rest : Items} {bytes others : List UInt8}

/-- The checked destructor skips the null first header and selects
the first nonempty payload without modifying memory. -/
theorem Pending.afterInitialNull
    (h : Pending p keep sp s.mem (array + 24) ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 750) (state : Leaving sp array stop ok s.regs)
    (more : array ≠ stop) (later : array + 24 ≠ stop)
    (read : UserSpan p.readable array 24) (empty : readLE s.mem array 8 = 0) :
    CheckedArrives p s
      (SelectedPayload base sp s.fsBase array stop (array + 24) ptr ok s.mem) := by
  have run := destroyFirst (f := s.flags) (fs := s.fsBase) env.code.1 state more
    read empty env.code.2.1
  rw [← pc] at run
  obtain ⟨small, mid, path, site, tls, same, leave, cur, _⟩ := run
  have next : Pending p keep sp mid.mem (array + 24) ((ptr, bytes) :: rest) := same.symm ▸ h
  have current : Cleanup p live base sp mid.fsBase canary ret r mid.mem := by
    rw [tls, same]
    exact env
  obtain ⟨_, t, step, selected⟩ := next.nextBefore current site leave cur later
  rw [tls, same] at selected
  exact ⟨small, t, path.trans step, selected⟩

end BtcLean.Impl.ISA.X86.Verify
