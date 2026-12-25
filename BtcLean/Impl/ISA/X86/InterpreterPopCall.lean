import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterPopCode

/-!
  # A call of popstack on x86-64

  Several handlers of EvalScript remove the top element with a call of
  popstack. That function jumps to the sized delete if the element has a
  block.

  Checked claims:
  * `Stage.popCall`: after the call the stack has lost its top element, and
    the registers that a function must keep have their old values.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out back : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {g : Nat → Word} {w : State} {post : State → Prop}

/-- The call removes the top element. -/
theorem Stage.popCall (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) [])
    (call : Calling E.sp fs g m coreAMD64PopStackBase back w) (arg : w.regs 7 = E.vec)
    (df : w.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (next : ∀ v, CallSite E.sp fs g back v →
      Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v) :
    Served p lib post w := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have stage := h.changes fixed (link_changes call) (by decide) (by decide)
  have linkedW := fixed.linked.work fixed.ses stage.work
  obtain ⟨header, end_, few, source, away, short⟩ := stage.top fixed
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  refine stage.popped (os := popSlots) (g := g) (back := back)
    (Q := fun t => t.pc = back ∧ t.fsBase = fs ∧ t.regs 4 = E.sp ∧
      ∀ j ∈ calleeSaved, t.regs j = g j) fixed df user (by decide) (by decide) ?_ ?_ ?_
  · obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
    obtain ⟨pcE, tls, mem, topW, kept⟩ := call
    dsimp only at *
    subst pcE tls
    rw [linkSlot_eq] at topW
    have := popBody (f := fW) (fs := fsW) (back := back) (guard := E.guard) linkedW
      room' topW arg user linkAt
      ((fixed.ses.canary stage.work).trans fixed.guard) fixed.ses.tls
      (fixed.frame.guard fixed.ses) readVec writeVec fixed.apart away
      (fixed.ses.away.mono fixed.inside).reads stage.stack.first end_ rfl few source
      (stage.topVec fixed) header.first header.stop
    obtain ⟨user, t, pathT, keep, ended, tlsT, keptT, rest⟩ := this
    refine ⟨user, t, pathT, t.mem, keep, ended, ?_⟩
    have keptT' (j : Nat) (mem : j ∈ calleeSaved) := (keptT j mem).trans (kept j mem)
    by_cases none : row.ptr = 0
    · rw [ite_eq_left none] at rest ⊢
      exact ⟨⟨rest.1, tlsT, rest.2, keptT'⟩, rfl⟩
    · rw [ite_eq_right none] at rest ⊢
      have linkT := (keep.read (Clear.apart (r := (E.sp + 18446744073709551608#64, 8))
        (List.forall_mem_cons.mpr ⟨((fixed.apart.mono (E.slot 18446744073709551608#64 8
          (by decide))).mono_right (vecEnd E)).symm, List.forall_mem_singleton.mpr
            (SlotsApart.spots (r := (18446744073709551576#64, 32))
              (s := (18446744073709551608#64, 8)) (by decide))⟩))).trans linkAt
      rw [← linkSlot_eq] at linkT
      exact ⟨⟨rest.1, tlsT, (same_store linkT).symm, rest.2.1.trans (linkSlot_eq _).symm, keptT'⟩,
        rest.2.2⟩
  · intro t dfT done _ stageT
    obtain ⟨pcT, tlsT, topT, keptT⟩ := done
    exact next t ⟨pcT, topT, keptT, tlsT, dfT⟩ stageT
  · exact fun v site _ stageV => next v site stageV

end BtcLean.Impl.ISA.X86.Interpreter
