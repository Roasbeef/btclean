import BtcLean.Impl.ISA.RV64.Chain.Connect.Entry
import BtcLean.Impl.ISA.RV64.Chain.ScriptFlags

/-!
# What the loop of `ConnectBlock` keeps in its frame

The function has stored its arguments and options before the loop. The first version of the proof
has the condition that the node runs without worker threads for scripts. Then the address of the
queue for the workers is null.

Checked claims:

* `ConnectSaved.copied`: the frame survives a step that keeps the fixed parts of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open Wide

variable {p : Permissions} {lib : Library} {r : Nat → Word} {cell D : Word} {flags : Flags}
  {enforce : Bool} {n : Nat} {mid heap : Memory}

/-- The fixed parts of the frame. The block has `n` transactions. The data for their script checks
starts at `D`. -/
structure ConnectSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (flags : Flags) (enforce : Bool) (D : Word) (n : Nat) (heap : Memory) : Prop extends
    ConnectEntry p lib cell r heap where
  /-- The script flags. -/
  mask : readLE heap (r 2 - 3040#64) 8 = flagArgument flags
  /-- There is no queue for workers. -/
  queue : readLE heap (r 2 - 3032#64) 8 = 0#64
  /-- The scripts are checked. -/
  checks : readLE heap (r 2 - 3000#64) 8 = 1#64
  /-- The address of the vector of heights. -/
  heights : readLE heap (r 2 - 2984#64) 8 = r 2 - 2176#64
  /-- There is no vector of checks for the workers. -/
  work : readLE heap (r 2 - 2976#64) 8 = 0#64
  /-- The address of the fee. -/
  fee : readLE heap (r 2 - 2968#64) 8 = r 2 - 2848#64
  /-- The flags of the relative locks. -/
  locks : readLE heap (r 2 - 2960#64) 8 = if enforce then 1#64 else 0#64
  /-- The start of the data for the script checks. -/
  data : readLE heap (r 2 - 2952#64) 8 = D
  /-- The vector of this data. -/
  vector : readLE heap (r 2 - 2200#64) 8 = D
  /-- Its end. -/
  vectorEnd : readLE heap (r 2 - 2192#64) 8 = D + BitVec.ofNat 64 (296 * n)
  /-- The end of its block. -/
  vectorEdge : readLE heap (r 2 - 2184#64) 8 = D + BitVec.ofNat 64 (296 * n)

/-- The frame survives a step that keeps the fixed parts of the stack. -/
theorem ConnectSaved.copied (h : ConnectSaved p lib cell r flags enforce D n mid)
    (same : Frozen p mid heap) (frame : ∀ q ∈ connectFixed r, Copy mid heap q.1 q.1 q.2) :
    ConnectSaved p lib cell r flags enforce D n heap := by
  simp only [connectFixed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at frame
  obtain ⟨one, two, three, four, five⟩ := frame
  obtain ⟨entry, mask, queue, checks, heights, work, fee, locks, data, vector, vectorEnd,
    vectorEdge⟩ := h
  refine ⟨entry.copied same ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold entryFixed
    rv_each ⟨one, copy_head two (by omega), five⟩
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
