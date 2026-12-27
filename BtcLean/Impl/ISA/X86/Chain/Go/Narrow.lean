import BtcLean.Impl.ISA.RV64.Chain.Go.Narrow
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # Fewer ranges for a part of a Go function on x86-64

  A function often takes several paths, and each of them writes only some of the
  ranges that the caller allows. A proof of one path names just these ranges. What
  the path leaves alone keeps its bytes.

  Checked claims:
  * `Ready.less`: the state at the entry allows fewer ranges.
  * `Returned.widen`: a return that writes fewer ranges is one that writes more. The
    other ranges have the same bytes.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Separate)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pc fs : Word} {f : Flags}
  {rs rs' l l' : List (Word × Nat)} {depth d cost c : Nat} {out out' : (Nat → Word) → Memory → Prop}
  {t : State}

/-- Fewer ranges, less stack and less cost. A range that the function may write can
become one that it only reads. -/
theorem Ready.less (h : Ready G S r m rs l depth cost) (sub : Covered rs' rs)
    (use : Covered l' (rs ++ l)) (apart : Separate rs' l') (deep : d ≤ depth) (cheap : c ≤ cost) :
    Ready G S r m rs' l' d c where
  link := h.link
  high := h.high
  clear s mem x one two := by
    obtain ⟨q, one', part⟩ := sub s mem
    exact h.clear q one' x one (part x two)
  forward := h.forward
  zero := h.zero
  thread := h.thread
  world := h.world
  stack := h.stack.less deep
  able s mem := by obtain ⟨q, one, part⟩ := sub s mem; exact (h.able q one).part part
  held s mem := by obtain ⟨q, one, part⟩ := sub s mem; exact (h.held q one).part part
  shown s mem := by
    obtain ⟨q, one, part⟩ := use s mem
    exact ((List.mem_append.mp one).elim (h.held q) (h.shown q)).part part
  separate := apart
  room := cheap.trans h.room

/-- A return from a path that writes fewer ranges. -/
theorem Returned.widen (h : Returned G ⟨pc, r, f, m, fs⟩ rs' c out t)
    (ready : Ready G S r m rs l depth cost) (sub : Covered rs' rs) (cheap : c ≤ cost)
    (next : ∀ q heap, out q heap → Spares rs rs' m heap → (∀ s ∈ l, Same s m heap) →
      out' q heap) : Returned G ⟨pc, r, f, m, fs⟩ rs cost out' t where
  at_ := h.at_
  top := h.top
  same := h.same
  forward := h.forward
  tls := h.tls
  live := h.live
  room := h.room.trans (Nat.add_le_add_left cheap _)
  tidy := h.tidy
  kept x safe off := h.kept x safe (outside_iff.mpr fun s mem hit => by
    obtain ⟨q, one, part⟩ := sub s mem
    exact outside_iff.mp off q one (part x hit))
  out := next _ _ h.out (fun s mem x hit off => h.kept x (ready.held s mem x hit) off)
    fun s mem x hit => h.kept x (ready.shown s mem x hit) (outside_iff.mpr fun u two other => by
      obtain ⟨q, one, part⟩ := sub u two
      exact ready.separate.away q one s mem x (part x other) hit)

end BtcLean.Impl.ISA.X86.Go
