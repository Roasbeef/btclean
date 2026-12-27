import BtcLean.Impl.ISA.Core.SchnorrPlaces
import BtcLean.Impl.ISA.Core.SchnorrOperands
import BtcLean.Impl.ISA.X86.CheckSchnorrTexts

/-!
  # A control point of x86-64 CheckSchnorrSignature

  After the prologue the function and its calls write the two local
  objects, the output cache and the stack below the frame. The caching
  checker also changes the marks of the signature cache. The saved registers
  and the return link stay in their slots.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Core (SchnorrPlaces outputCache)
open StackBlock (spots)

/-- The ranges that change before the verifier runs. -/
abbrev before (sp : Word) (P : SchnorrPlaces) : List (Word × Nat) :=
  outputCache P.exec ++ spots sp [owned]

/-- All ranges that change, except for the error. -/
abbrev writes (sp : Word) (P : SchnorrPlaces) : List (Word × Nat) :=
  P.spare ++ spots sp [owned]

/-- The function called in the state `s` is at offset `off` with stack
pointer `top` and the callee-saved registers of `g`. Only the ranges in `ws`
changed. -/
structure Point (sp : Word) (s : State) (ws : List (Word × Nat)) (g : Nat → Word)
    (top off : Word) (t : State) : Prop where
  /-- The program counter and the registers. -/
  site : CallSite top s.fsBase g (here + off) t
  /-- The words that the epilogue reads. -/
  slots : Slots t.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
    (readLE s.mem (sp + 152#64) 8))
  /-- The bound on the changes. -/
  mem : Changes ws s.mem t.mem

variable {sp top off : Word} {s t : State} {P : SchnorrPlaces} {g : Nat → Word}
  {m heap : BtcLean.Impl.Btcd.RiscV.Memory}

/-- The early changes are among all changes. -/
theorem before_writes (h : Changes (before sp P) m heap) : Changes (writes sp P) m heap :=
  h.mono fun _ mem => (List.mem_append.mp mem).elim
    (fun mem => List.mem_append_left _ (List.mem_append_left _ mem)) (List.mem_append_right _)

/-- A point before the verifier runs is a point of the whole function. -/
theorem Point.early (h : Point sp s (before sp P) g top off t) :
    Point sp s (writes sp P) g top off t := ⟨h.site, h.slots, before_writes h.mem⟩

end BtcLean.Impl.ISA.X86.CheckSchnorr
