import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # A caller that prepares its ranges on x86-64

  A caller has some free memory. It writes objects there before it calls a
  function. Some of them are inputs that no function changes, and the function
  may write others.

  Checked claims:
  * `Ready.prepared`: the function can start behind these writes.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Able Extends Given Held Off extends_keep live_same room_same)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {r : Nat → Word} {m m' : Memory}
  {rs l rs' l' K : List (Word × Nat)} {depth cost : Nat}

/-- The caller has written its ranges `rs`. Then the parts `K` of them become
inputs. -/
theorem Ready.prepared (h : Ready G S r m rs l depth cost) (writes : Changes rs m m')
    (sub : Covered rs' rs) (use : Covered l' (rs ++ l)) (apart : RV64.Go.Separate rs' l')
    (inner : Covered K rs) (off : ∀ s ∈ K, Off G.base s) (away : ∀ s ∈ rs', Away s K) :
    Ready G (S.keep m' K) r m' rs' l' depth cost ∧ Extends S (S.keep m' K) := by
  have world := h.world.stores h.able writes
  have held : ∀ s ∈ rs ++ l, Held G.base (r 4) m' s := fun s mem => by
    have old := (List.mem_append.mp mem).elim (h.held s) (h.shown s)
    exact old.grown fun x live => by rwa [live_same h.able writes]
  have part : ∀ s ∈ rs', Held G.base (r 4) m' s ∧ Able G.base S s := fun s mem => by
    obtain ⟨q, own, part⟩ := sub s mem
    exact ⟨(held q (List.mem_append_left _ own)).part part, (h.able q own).part part⟩
  have link := read_agree (a := r 4) (n := 8) fun x hit =>
    writes x (outside_iff.mpr fun s mem other => h.clear s mem x hit other)
  refine ⟨{
    link := link ▸ h.link
    high := h.high
    clear := fun s mem x hit other => by
      obtain ⟨q, own, part⟩ := sub s mem
      exact h.clear q own x hit (part x other)
    forward := h.forward
    zero := h.zero
    thread := h.thread
    world := world.keep fun s mem => ?_
    stack := h.stack.keep world
    able := fun s mem => (part s mem).2.keep (away s mem)
    held := fun s mem => (part s mem).1
    shown := fun s mem => ?_
    separate := apart
    room := (room_same h.able writes).symm ▸ h.room }, extends_keep world.still⟩
  · obtain ⟨q, own, part⟩ := inner s mem
    exact (off s mem).lasting ((held q (List.mem_append_left _ own)).part part)
  · obtain ⟨q, own, part⟩ := use s mem
    exact (held q own).part part

end BtcLean.Impl.ISA.X86.Go
