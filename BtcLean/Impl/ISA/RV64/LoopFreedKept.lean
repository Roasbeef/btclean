import BtcLean.Impl.ISA.RV64.LoopFreed

/-!
  # What survives a change of the header of the main stack on RV64

  Checked claims:
  * `Freed.more`: the premises hold for more inputs.
  * `Freed.stretch`: the other inputs and the frame survive the run of the loop.
  * `Freed.slot`: so do the words of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {w w' : Turn} {m heap : Memory} {cost off n : Nat}

namespace Freed

/-- The premises hold for more inputs. -/
theorem more (h : Freed j w) (sub : ∀ x, w.I x → w'.I x) (same : w'.g = w.g) : Freed j w' :=
  ⟨h.extra, by rw [same]; exact h.guard.mono fun x mem => ⟨sub x mem.1, mem.2⟩⟩

/-- The premises survive the run of a script. -/
theorem went {k : Job} (F : Freed j w) (went : Went k w w' cost m heap) : Freed j w' :=
  F.more (fun x mem => (went.inputs x).mpr (.inl mem)) went.same.2.1

/-- The other inputs and the frame survive the run of the loop. -/
theorem stretch (F : Freed j w) (h : Primed j w m)
    (s : GoSpent j.H w.a.sp ((j.pl.vm + 288, 24) :: stretchWords j w) cost m heap) :
    (∀ x, headless j.pl.vm w.I x → heap x = m x) ∧
      GoFrame j.p j.H w.a w.g (headless j.pl.vm w.I) heap heap ∧
      j.extra (headless j.pl.vm w.I) heap := by
  have top : 16 ≤ w.a.top := h.area.2
  have spare : ∀ x, headless j.pl.vm w.I x →
      Outside ((j.pl.vm + 288, 24) :: stretchWords j w) x := fun x mem r one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact Nat.not_lt.mp mem.2
    rcases List.mem_append.mp one with one | one
    · rcases List.mem_cons.mp one with rfl | one
      · exact h.frame.held.off_high (h.frame.off x mem.1) (by omega)
      · exact (h.holds.still r one).apart x mem.1
    · exact (h.holds.owned r one).apart x mem.1
  have same : ∀ x, headless j.pl.vm w.I x → heap x = m x :=
    fun x mem => s.kept x (h.frame.safe x mem.1) (spare x mem)
  exact ⟨same, (s.frame (h.frame.fewer (fun _ => And.left) F.guard) spare).rebase,
    j.steady _ _ _ _ (F.extra _ _ h.extra) fun x mem => ⟨mem, same x mem⟩⟩

/-- The words of the caller survive, except for the argument slot of Step. -/
theorem slot (_ : Freed j w) (h : Primed j w m)
    (s : GoSpent j.H w.a.sp ((j.pl.vm + 288, 24) :: stretchWords j w) cost m heap)
    (place : off + n ≤ 8 ∨ 16 ≤ off) (high : off + n ≤ w.a.top) :
    readLE heap (w.a.sp + word off) n = readLE m (w.a.sp + word off) n := by
  refine s.read (h.frame.slot high) fun r mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (h.header_owned.frame h.frame high).flip
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact h.frame.clear (by omega) high (by have := h.area.2; omega)
    · exact ((h.holds.still r mem).frame h.frame high).flip
  · exact ((h.holds.owned r mem).frame h.frame high).flip

end Freed

end BtcLean.Impl.ISA.RV64.Loop
