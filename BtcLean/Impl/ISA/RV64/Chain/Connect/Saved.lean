import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.BlockImages.CoreHeightsRV64
import BtcLean.Impl.ISA.RV64.Chain.Connect.Places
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
    (flags : Flags) (enforce : Bool) (D : Word) (n : Nat) (heap : Memory) : Prop where
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 120#64) 8 = readLE heap cell 8
  /-- The chain state object. -/
  object : readLE heap (r 2 - 3096#64) 8 = r 10
  /-- The option to check the block only. -/
  just : readLE heap (r 2 - 3056#64) 8 = r 15
  /-- The state for the verdict. -/
  state : readLE heap (r 2 - 3048#64) 8 = r 12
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
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code of the function. -/
  code : Linked p CoreConnectRV64.image heap
  /-- The code of the coin cache. -/
  coins : Linked p CoreCoinsRV64.image heap
  /-- The code of the block checks. -/
  blocks : Linked p CoreBlockRV64.image heap
  /-- The code of the block index. -/
  headers : Linked p CoreHeaderRV64.image heap
  /-- The code of the vector of heights. -/
  grows : Linked p CoreHeightsRV64.image heap

/-- The frame survives a step that keeps the fixed parts of the stack. -/
theorem ConnectSaved.copied (h : ConnectSaved p lib cell r flags enforce D n mid)
    (same : Frozen p mid heap) (frame : ∀ q ∈ connectFixed r, Copy mid heap q.1 q.1 q.2) :
    ConnectSaved p lib cell r flags enforce D n heap := by
  have guard := fixed_copy same h.host.guardFixed
  simp only [connectFixed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at frame
  obtain ⟨one, two, three, four, five⟩ := frame
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, object, just, state,
    mask, queue, checks, heights, work, fee, locks, data, vector, vectorEnd, vectorEdge, host, code,
    coins, blocks, headers, grows⟩ := h
  have host := host.frozen same
  have code := code.frozen same
  have coins := coins.frozen same
  have blocks := blocks.frozen same
  have headers := headers.frozen same
  have grows := grows.frozen same
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
