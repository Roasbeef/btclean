import BtcLean.Impl.ISA.RV64.CacheFrame
import BtcLean.Impl.ISA.RV64.CacheWorld
import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.FrameWrites

/-!
  # A point in the code of the signature cache on RV64

  Behind its prologue a function keeps the caller's registers and the stack
  guard in fixed slots. It writes only to the part of its stack block below
  these slots and to the table.

  Checked claims:
  * The facts at one point carry over to the next one.
-/

namespace BtcLean.Impl.ISA.RV64.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Core (CacheImports CacheTable)
open CoreSha (saved)
open CoreSpend (CallSite)
open Hasher (Env Kept Listed Point slots)
open StackBlock (Nested Within spots)

/-- The facts at the offset `off` of a function. `r` has the registers at its
entry and `g` the live registers. The function may change the ranges `q` of the
table. -/
structure Body (F : Frame) (p : Permissions) (sp : Word) (T : CacheTable) (I : CacheImports)
    (cell guard : Word) (q : List (Word × Nat)) (base : Memory) (r g : Nat → Word) (off : Word)
    (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = F.routine.base + off
  /-- The stack pointer. -/
  top : t.regs 2 = sp
  /-- The live registers. -/
  live : ∀ j ∈ saved, t.regs j = g j
  /-- The memory that the code uses. -/
  world : World p F.zone sp T I cell guard t.mem
  /-- The caller's registers and the guard are in their slots. -/
  kept : Kept F.table F.own t.mem sp guard r
  /-- Only the stack block and the table have changed. -/
  mem : Changes (spots sp [F.zone] ++ q) base t.mem

variable {F : Frame} {p : Permissions} {sp : Word} {T : CacheTable} {I : CacheImports}
  {cell guard : Word} {q : List (Word × Nat)} {base : Memory} {r g g' : Nat → Word}
  {off off' : Word} {t u : State} {os : List (Word × Nat)}

/-- The environment of the function. -/
theorem Body.env (h : Body F p sp T I cell guard q base r g off t)
    (text : BtcLean.Impl.Btcd.RiscV.Text.Mapped F.routine.base F.routine.code t.mem ∧
      TextAccess p F.routine.base F.routine.code.size) : Env F.routine p sp t.mem := by
  simpa using h.world.env (Q := F.routine) (d := 0) text F.fit (by decide)

/-- The point without the facts about the memory. -/
theorem Body.point (h : Body F p sp T I cell guard q base r g off t) :
    Point F.routine sp t.mem [] g off t := ⟨h.pc, h.top, h.live, .refl⟩

/-- The facts at a later point, after writes to the free parts of the stack
block and to the table. -/
theorem Body.next {qs : List (Word × Nat)} (h : Body F p sp T I cell guard q base r g off t)
    (part : ∀ x ∈ q, x ∈ T.moving) (site : CallSite sp g' (F.routine.base + off') u)
    (keep : Changes (spots sp os ++ qs) t.mem u.mem) (small : ∀ o ∈ os, Listed F.free o.1 o.2)
    (sub : ∀ x ∈ qs, x ∈ q) : Body F p sp T I cell guard q base r g' off' u := by
  replace keep : Changes (spots sp F.free ++ q) t.mem u.mem := by
    refine keep.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨f, own, fits⟩ := small o inside
      exact ⟨(sp + f.1, f.2), List.mem_append_left _ (List.mem_map.mpr ⟨f, own, rfl⟩),
        .offsets fits⟩
    · exact ⟨x, List.mem_append_right _ (sub x mem), .refl⟩
  have wide : Changes (spots sp F.free ++ T.moving) t.mem u.mem := keep.mono fun x mem =>
    (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
      List.mem_append_right _ (part x mem)
  refine ⟨site.pc, site.top, site.kept, h.world.after wide F.inside, h.kept.after keep ?_,
    h.mem.trans ?_⟩
  · intro s own x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact StackBlock.clearSpot sp s.1 s.2 (F.clear s own) x mem
    · have away := (h.world.moves x (part x mem)).2
      exact (away.clear (os := [s]) (by simpa [Within] using F.held s own) (sp + s.1, s.2)
        (by simp [spots])).flip
  · refine keep.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨f, own, rfl⟩ := List.mem_map.mp mem
      exact ⟨(sp + F.zone.1, F.zone.2), by simp [spots], .offsets (F.inside f own)⟩
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩

/-- The same after instructions that write only to the stack block. -/
theorem Body.write (h : Body F p sp T I cell guard q base r g off t)
    (part : ∀ x ∈ q, x ∈ T.moving) (site : CallSite sp g' (F.routine.base + off') u)
    (keep : Changes (spots sp os) t.mem u.mem) (small : ∀ o ∈ os, Listed F.free o.1 o.2) :
    Body F p sp T I cell guard q base r g' off' u :=
  h.next (qs := []) part site (by simpa using keep) small (by simp)

/-- The facts after the prologue. -/
theorem Body.start {m : Memory} (w : World p F.zone sp T I cell guard base)
    (at_ : Point F.routine sp m [] g off t) (keep : Changes (spots sp os) base m)
    (small : Within F.zone os) (kept : Kept F.table F.own m sp guard r) :
    Body F p sp T I cell guard q base r g off t := by
  have same : t.mem = m := funext fun x => at_.mem x (by simp [Outside])
  refine ⟨at_.pc, at_.top, at_.kept, same ▸ w.within keep small, same ▸ kept, same ▸ ?_⟩
  refine keep.parts fun x mem => ?_
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact ⟨(sp + F.zone.1, F.zone.2), by simp [spots], .offsets (small o inside)⟩

end BtcLean.Impl.ISA.RV64.CacheTables
