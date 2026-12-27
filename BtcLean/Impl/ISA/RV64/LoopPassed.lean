import BtcLean.Impl.ISA.RV64.LoopLeaves
import BtcLean.Impl.ISA.RV64.LoopPassing

/-!
  # Step checks the result of a script on RV64

  After the output script of a P2SH input, and after the script that leaves a witness
  program, Step calls CheckErrorCondition.

  Checked claims:
  * The function returns nil exactly if the top of the main stack is true. It then
    removes this item. All that Step needs later survives.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {r : Nat → Word}
  {link back ret : Word} {items : List Item} {n k cost more : Nat} {rs qs ex : List (Word × Nat)}

namespace Passing

/-- The premises of the opcode proofs still hold. -/
theorem extra (h : Passing j w back link n rs cost m heap) : j.extra w.I heap :=
  j.steady _ _ _ _ h.ready.extra fun x mem => ⟨mem, h.same x mem⟩

/-- The stack area of the loop with the main stack. -/
theorem stage (h : Passing j w back link n rs cost m heap) :
    Handler.Stage (ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩ heap) w.a
      heap := by
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have old : Handler.Stage (ground j v m) v.a m := h.ready.holds.stage h.ready.frame
  exact old.rebase h.frames.frame h.same h.spent.grown

/-- A call that writes neither the header of the list nor other words of the loop
keeps this header. -/
theorem head_kept (h : Passing j w back link n rs cost m heap) (E : Extra j w ex m)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: qs) more heap out)
    (inner : ∀ r ∈ qs, r ∈ ex ++ [(j.pl.vm + 296, 8)]) :
    ∀ x, Hits (j.pl.vm + 128, 24) x → out x = heap x := by
  intro x hit
  have own := (h.ready.late_own _ (.head _)).after h.spent.grown
  have safe : j.H.Safe w.a.sp heap x := by
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact own.safe.2 o lt
  refine (spent_up h.frames.frame (by decide) h.frames.area.1 s).kept _ safe fun r one => ?_
  by_contra! inside
  rcases List.mem_append.mp (inner r one) with one | one
  · exact (E r one).2 (j.pl.vm + 128, 40) (.inl (.head _)) x inside
      (Part.head (a := j.pl.vm + 128) (k := 24) (n := 40) (by decide) _ hit)
  · obtain rfl := List.mem_singleton.mp one
    exact field_apart h.ready.holds.engine.read.1 128 24 296 8 (by decide) (by decide) _ hit inside

/-- CheckErrorCondition looks at the top of the main stack. -/
theorem asks (h : Passing j w back link n rs cost m heap)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib) (deep : 464 ≤ w.a.depth)
    (tap : j.pl.tap = 0) (count : readLE heap (j.pl.vm + 136) 8 = word k)
    (le : k ≤ n ∧ n < 2 ^ 62)
    (st : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (few : items.length ≤ 1000)
    (room : j.H.charge 24 + j.H.charge 24 ≤ j.H.room heap) (from_ : r 1 = ret)
    (even : ret &&& ~~~1 = ret) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g)
    (self : r 10 = j.pl.vm) (last : r 11 = 0) :
    Served j.p lib (fun t => t.pc = ret ∧ t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧
      GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: [(j.pl.vm + 296, 8)])
        (j.H.charge 24 + j.H.charge 24) heap t.mem ∧
      ((TopTrue false (items.map Item.bytes) ∧ t.regs 10 = 0 ∧
        Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows items.tail) ∨
        (¬TopTrue false (items.map Item.bytes) ∧ t.regs 10 ≠ 0)))
      ⟨btcdRV64CheckErrorConditionBase, r, heap⟩ := by
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have calls : Calls (ground j v heap) (w.a.depth - 256) btcdRV64CheckErrorConditionBase
      ⟨btcdRV64CheckErrorConditionBase, r, heap⟩ := by
    refine ⟨rfl, by dsimp only; rw [from_]; exact even, thread, ?_⟩
    dsimp only
    rw [stack]
    exact h.stage.callee (k := 256) (d := w.a.depth - 256) (top := 48) (by omega)
      (by have := h.frames.area.2; omega) rfl
  have e : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have still := (h.ready.holds.still (j.pl.vm + 128, 40) (.head _)).after h.spent.grown
  refine checkErrorCondition (clean := false) (C v heap h.extra) calls (by omega) st st.2.1 self
    (fun out one => ?_) room fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3⟩ spent3 judged => ?_
  · dsimp only at one last ⊢
    rw [stack] at one
    rw [last]
    have up : GoSpent j.H w.a.sp [] 0 heap out :=
      spent_up h.frames.frame (by decide) h.frames.area.1 (one.wider nofun le_rfl)
    have kept : ∀ x, w.I x → out x = heap x := fun x mem =>
      up.kept x (h.frames.frame.safe x mem) nofun
    have flags : readLE out j.pl.vm 4 = readLE m j.pl.vm 4 :=
      read_first (n := 128) (fun x hit => by
        obtain ⟨o, lt, rfl⟩ := hit.offset
        have mem := (e.fixed (j.pl.vm, 128) (.head _)).2 o lt
        exact (kept _ mem).trans (h.same _ mem)) (by have := e.read.1; omega) (by decide)
    have fields : ∀ x, Hits (j.pl.vm + 384, 48) x → out x = m x := by
      have span := h.ready.holds.fields h.ready.frame.safe fun r mem =>
        (h.ready.holds.still r mem).safe
      intro x hit
      refine Eq.trans ?_ (h.fields x hit)
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact up.kept _ ((span.2 i lt).grown h.spent.grown) nofun
    have zero := read_part fields (e.read.field 384 48 (by decide)).1 (off := 40) (k := 8)
      (by decide)
    rw [BitVec.add_assoc] at zero
    refine ⟨⟨.inl rfl, ?_, zero.trans (e.tap.trans tap), .inl rfl⟩, n, k, ?_, ?_, by omega, le.1⟩
    · change readLE out j.pl.vm 4 &&& 32 = 0
      rw [flags, e.flags]
      cases j.ctx.flags
      decide +revert +kernel
    · have := up.read (still.safe.field 24 8 (show 24 + 8 ≤ 40 by decide)) fun _ => nofun
      dsimp only at this
      rw [BitVec.add_assoc] at this
      exact this.trans h.index
    · have := up.read (still.safe.field 8 8 (show 8 + 8 ≤ 40 by decide)) fun _ => nofun
      dsimp only at this
      rw [BitVec.add_assoc] at this
      exact this.trans count
  dsimp only at pc3 sp3 g3 spent3 judged
  rw [stack] at spent3
  rw [← passes_iff]
  exact .done ⟨pc3.trans from_, sp3.trans stack, g3.trans thread,
    spent3.wider (fun q mem => List.mem_cons_of_mem _ mem) le_rfl,
    judged.imp (fun ⟨yes, zero, _, held⟩ => ⟨yes, zero, held⟩) id⟩

end Passing

end BtcLean.Impl.ISA.RV64.Loop
