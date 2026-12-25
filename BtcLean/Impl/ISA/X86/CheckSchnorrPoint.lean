import BtcLean.Impl.ISA.Core.SchnorrPlaces
import BtcLean.Impl.ISA.Core.SchnorrOperands
import BtcLean.Impl.ISA.X86.CheckSchnorrTexts

/-!
  # A control point of x86-64 CheckSchnorrSignature

  After the prologue the function and its calls write the two local
  objects, the output cache and the stack below the frame. The saved
  registers and the return link stay in their slots.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Core (SchnorrPlaces outputCache)
open StackBlock (spots)

/-- All ranges that change, except for the error. -/
abbrev writes (sp : Word) (P : SchnorrPlaces) : List (Word × Nat) :=
  outputCache P.exec ++ spots sp [owned]

/-- The function called in the state `s` is at offset `off` with stack
pointer `top` and the callee-saved registers of `g`. -/
structure Point (sp : Word) (s : State) (P : SchnorrPlaces) (g : Nat → Word) (top off : Word)
    (t : State) : Prop where
  /-- The program counter and the registers. -/
  site : CallSite top s.fsBase g (here + off) t
  /-- The words that the epilogue reads. -/
  slots : Slots t.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
    (readLE s.mem (sp + 152#64) 8))
  /-- The bound on the changes. -/
  mem : Changes (writes sp P) s.mem t.mem

end BtcLean.Impl.ISA.X86.CheckSchnorr
