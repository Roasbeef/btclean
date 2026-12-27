import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Framed

/-!
# The frame of a function that returns a block

`Framed` includes a bound for the changes of a function that returns no block. This module has
the other parts of a frame alone.

Checked claims:

* `Framed.held`: a frame has these parts.
* `FrameHeld.upper`, `FrameHeld.after`: they survive a step that keeps the bytes of the frame.
* `leads_known`: a proof may forget the exact registers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The frame of `depth` bytes without a bound for the changes. -/
structure FrameHeld (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (depth guard : Nat) (saves : List (Nat × Nat)) (same : List Nat) (r u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H cell heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - BitVec.ofNat 64 depth
  /-- The registers that the function does not use. -/
  kept : Keeps same u r
  /-- The saved registers. -/
  saved : SavedAt r heap saves
  /-- The guard. -/
  guarded : readLE heap (r 2 - BitVec.ofNat 64 guard) 8 = readLE heap cell 8

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word}
  {depth total guard : Nat} {saves : List (Nat × Nat)} {same : List Nat}
  {S : List (Word × Nat)} {c : Nat} {r u w : Nat → Word} {m heap out : Memory}

/-- The parts of a frame. -/
theorem Framed.held (h : Framed p lib H cell depth total guard saves same S c r u m heap) :
    FrameHeld p lib H cell depth guard saves same r u heap :=
  ⟨h.setting, h.top, h.kept, h.saved, h.guarded⟩

/-- The frame after a step that keeps its upper `n` bytes. The function may write to the rest. -/
theorem FrameHeld.upper {n : Nat} (h : FrameHeld p lib H cell depth guard saves same r u heap)
    (still : Frozen p heap out)
    (copy : Copy heap out (r 2 - BitVec.ofNat 64 n) (r 2 - BitVec.ofNat 64 n) n)
    (top : w 2 = u 2) (kept : Keeps same w u)
    (fit : ∀ q ∈ (guard, 0) :: saves, 8 ≤ q.1 ∧ q.1 ≤ n := by decide) :
    FrameHeld p lib H cell depth guard saves same r w out := by
  obtain ⟨setting, u2, keep, saved, guarded⟩ := h
  have here := fit _ (.head _)
  refine ⟨setting.frozen still, top.trans u2, fun i mem => (kept i mem).trans (keep i mem),
    saved.copied copy fun q mem => fit q (.tail _ mem), ?_⟩
  rw [frame_word copy here.1 here.2, guarded]
  exact (read_copied (fixed_copy still setting.host.guardFixed)).symm

/-- The frame after a step that keeps its bytes. -/
theorem FrameHeld.after (h : FrameHeld p lib H cell depth guard saves same r u heap)
    (still : Frozen p heap out)
    (copy : Copy heap out (r 2 - BitVec.ofNat 64 depth) (r 2 - BitVec.ofNat 64 depth) depth)
    (top : w 2 = u 2) (kept : Keeps same w u)
    (fit : ∀ q ∈ (guard, 0) :: saves, 8 ≤ q.1 ∧ q.1 ≤ depth := by decide) :
    FrameHeld p lib H cell depth guard saves same r w out := h.upper still copy top kept fit

/-- Replace the registers by variables of which only the listed facts are known. -/
theorem leads_known {known : (Nat → Word) → Prop} {pc : Word} {post : State → Prop} (now : known r)
    (k : ∀ q, known q → Leads p lib ⟨pc, q, m⟩ post) : Leads p lib ⟨pc, r, m⟩ post :=
  k r now

end BtcLean.Impl.ISA.RV64.Chain
