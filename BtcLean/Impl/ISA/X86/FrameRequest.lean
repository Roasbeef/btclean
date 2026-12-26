import BtcLean.Impl.ISA.X86.FrameState

/-!
  # A block from malloc between two steps of a routine on x86-64

  Checked claims:
  * The routine owns the new block and keeps its variables and its other
    blocks.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs back sp : Word} {A : FrameShape}
  {rest mine blocks : List (Word × Nat)} {k n : Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- A new block from malloc. A large request uses up several units of the
room. -/
theorem FrameState.requestLarge
    (h : FrameState H S base start A sp rest mine (k + units n) u.mem vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (call : Calling sp fs g m (HeapService.malloc).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 ≠ 0 →
      FrameState H S base start A sp rest mine k v.mem vals ((v.regs 0, n) :: blocks) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  have scratch : ∃ r ∈ A.range sp :: rest, Part (callRange sp) r :=
    ⟨A.range sp, List.mem_cons_self, A.slots fixed.calls _ (by simp [spots, callSlots,
      callRange])⟩
  refine CheckSig.requestLarge fixed.ses fixed.frame
    (fixed.usable.low _ (List.mem_singleton_self _)) fixed.usable.small call df user h.work
    trail scratch count pos limit fun v site grant work trail' => ?_
  exact next v site grant.nonzero ⟨h.kept (rs := []) (os := callSlots) fixed grant.keeps (by simp)
    above.gap above.fits, work, _, trail', List.forall_mem_cons.mpr ⟨List.mem_cons_self,
      fun b mem => List.mem_cons_of_mem _ (listed b mem)⟩⟩

/-- A new block from malloc. -/
theorem FrameState.request (h : FrameState H S base start A sp rest mine (k + 1) u.mem vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (call : Calling sp fs g m (HeapService.malloc).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 ≠ 0 →
      FrameState H S base start A sp rest mine k v.mem vals ((v.regs 0, n) :: blocks) →
      Served p lib post v) : Served p lib post u :=
  FrameState.requestLarge (n := n) (by rwa [units_one limit]) fixed above call df user count pos
    (limit.trans (by decide)) next

end BtcLean.Impl.ISA.X86
