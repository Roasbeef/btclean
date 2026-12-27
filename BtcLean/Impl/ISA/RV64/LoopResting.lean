import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Impl.ISA.RV64.FinalCheck
import BtcLean.Impl.ISA.RV64.LoopOver
import BtcLean.Impl.ISA.RV64.LoopTurns

/-!
  # The final check of btcd's loop on RV64

  After the last script the loop calls CheckErrorCondition and returns its
  result.

  Checked claims:
  * The loop returns nil if and only if the final stack meets the rule.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The rule on the items of the memory. -/
theorem passes_iff {clean : Bool} {items : List Item} :
    Passes clean items ↔ TopTrue clean (items.map Item.bytes) := by
  cases items with
  | nil => exact Iff.rfl
  | cons x rest => simp [Passes, TopTrue]

/-- The engine is done, and the main stack has the given items. All words that the check
needs are in place. -/
structure Resting (j : Job) (w : Turn) (link : Word) (items : List Item) (t : State) : Prop where
  /-- The loop is behind its call of Step. -/
  pc : t.pc = btcdRV64ExecuteLoopBase + word 40
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The engine is done, and there is no error. -/
  reply : t.regs 10 = 1 ∧ t.regs 11 = 0
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp t.mem
  /-- The premises of the opcode proofs. They include the linked code. -/
  extra : j.extra w.I t.mem
  /-- The stack area of the loop and the main stack. -/
  stage : Handler.Stage (ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩ t.mem)
    w.a t.mem
  /-- The words of the engine that no opcode changes. -/
  still : ∀ r ∈ stillWords j.pl.vm, GoOwned j.p j.H w.a w.I r.1 r.2 t.mem
  /-- The amount of the spent output is an input. -/
  amount : j.pl.vm.toNat + 440 ≤ 2 ^ 64 ∧ Span w.I (j.pl.vm + 416) 8
  /-- The index is behind the last script. -/
  index : ∃ i k, readLE t.mem (j.pl.vm + 152) 8 = word i ∧
    readLE t.mem (j.pl.vm + 136) 8 = word k ∧ k ≤ i ∧ i < 2 ^ 62
  /-- The main stack. -/
  held : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows items
  /-- It is within the limit. -/
  few : items.length ≤ 1000

variable {j : Job} {lib : Library} {w : Turn} {t : State} {link : Word} {clean : Bool}

/-- The loop checks the final stack and returns. -/
theorem Resting.leaves {items : List Item} (h : Resting j w link items t)
    (N : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (top : 48 ≤ w.a.top) (deep : 208 ≤ w.a.depth)
    (room : j.H.charge 24 + j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ heap, (∀ x, w.I x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm 1 heap clean) :
    Served j.p lib
      (Over j w link [(j.pl.vm + 296, 8)] (TopTrue clean (items.map Item.bytes)) t.mem) t := by
  obtain ⟨pc, r, m1⟩ := t
  obtain ⟨pc, stack, thread, ⟨done, good⟩, hold, extra, stage, still, amount, index, st, small⟩ := h
  dsimp only at pc stack thread done good hold extra stage still index room rules st
  subst pc
  have frame : GoFrame j.p j.H w.a w.g w.I m1 m1 := stage.frame
  have loop := N _ _ extra
  have whole := frame.held.base frame.held.read
  have area : Span j.p.readable w.a.sp 40 :=
    ⟨by have := whole.1; omega, fun i hi => whole.2 i (by omega)⟩
  refine Served.block (Rounds.checks loop.2.2 loop.1 done good stack area frame.aligned hold.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, last1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 self1 last1 mem1
  subst pc1 mem1
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have calls : Calls (ground j v m1) w.a.depth btcdRV64CheckErrorConditionBase
      ⟨btcdRV64CheckErrorConditionBase, r1, m1⟩ := by
    refine ⟨rfl, by dsimp only; rw [link1]; decide, g1.trans thread, ?_⟩
    dsimp only
    rw [sp1]
    exact stage.enter le_rfl top
  have list := still (j.pl.vm + 128, 40) (.head _)
  refine checkErrorCondition (clean := clean) (C v m1 extra) calls deep st st.2.1 self1
    (fun heap one => ?_) room fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent2 judged => ?_
  · dsimp only at one last1 ⊢
    rw [sp1] at one
    rw [last1]
    have kept {o : Word} {n : Nat} (own : GoOwned j.p j.H w.a w.I o n m1) :
        ∀ x, Hits (o, n) x → heap x = m1 x := by
      intro x hit
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact one.kept _ (own.safe.2 i lt) nofun
    have same : ∀ x, w.I x → heap x = m1 x := fun x mem => one.kept x (frame.safe x mem) nofun
    refine ⟨rules heap same (fields_same amount.1 amount.2 same fun r mem => kept (still r mem)),
      ?_⟩
    obtain ⟨i, k, at_, count, le, lim⟩ := index
    refine ⟨i, k, ?_, ?_, by omega, le⟩
    · have := read_part (kept list) list.read.1 (off := 24) (k := 8)
        (show 24 + 8 ≤ 40 by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans at_
    · have := read_part (kept list) list.read.1 (off := 8) (k := 8)
        (show 8 + 8 ≤ 40 by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans count
  dsimp only at pc2 sp2 g2 spent2 judged
  rw [link1] at pc2
  subst pc2
  rw [sp1] at spent2
  have own : GoOwned j.p j.H w.a w.I (j.pl.vm + 296) 8 m1 := stage.depth
  have spare : ∀ x, w.I x → Outside [(j.pl.vm + 296, 8)] x := fun x mem q one => by
    obtain rfl := List.mem_singleton.mp one
    exact own.apart x mem
  have loop2 := N _ _ (j.steady _ _ _ m2 extra fun x mem =>
    ⟨mem, spent2.kept x (frame.safe x mem) (spare x mem)⟩)
  have link2 : readLE m2 w.a.sp 8 = link := by
    have slot := frame.slot (off := 0) (k := 8) (by omega)
    have clear := (own.frame frame (show 0 + 8 ≤ w.a.top by omega)).flip
    rw [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at slot clear
    exact (spent2.read slot fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact clear).trans hold.1
  refine Served.block (Rounds.leaves loop2.2.2 loop2.1 (sp2.trans sp1)
    (slot_first 8 area frame.aligned (by decide) (by decide)) link2)
    fun t ⟨pc, sp, g, ten, mem⟩ => .done ⟨pc, sp, g.trans (g2.trans (g1.trans thread)), ?_, _, by
      rw [mem]; exact spent2⟩
  rw [ten, ← passes_iff]
  rcases judged with ⟨yes, zero, _, _⟩ | ⟨no, some⟩
  · exact ⟨fun _ => yes, fun _ => zero⟩
  · exact ⟨fun zero => absurd zero some, fun yes => absurd yes no⟩

end BtcLean.Impl.ISA.RV64.Loop
