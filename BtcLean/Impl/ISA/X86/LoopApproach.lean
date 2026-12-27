import BtcLean.Impl.ISA.LoopStretch
import BtcLean.Impl.ISA.X86.LoopAtCall

/-!
  # The loop calls Step on x86-64

  The loop keeps two words in its frame while it calls Step for each opcode. The first
  opcode of a witness script can start with more items than the limit of the rule. This
  module says what the loop needs then: the table of the main stack has room for the next
  opcode.

  Checked claims:
  * The frame of the loop survives a stretch.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

/-- The words that the loop keeps in its frame: the link, and the engine in the
argument slot of its caller. The offsets start at the entry of Step. -/
def Holding (link vm sp : Word) (m : Memory) : Prop :=
  readLE m (sp + word 32) 8 = link ∧ readLE m (sp + word 40) 8 = vm

/-- The loop calls Step at the place `w`, for a stack of any size. The word `link` is the
return address of the loop. -/
structure Approach (j : Job) (w : Turn) (link : Word) (s : State) : Prop where
  /-- Execution is at the entry of Step. -/
  call : AtCall j w s
  /-- Step returns to the loop. -/
  back : readLE s.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31
  /-- The frame of the loop. -/
  kept : Holding link j.pl.vm w.a.sp s.mem
  /-- The tables of the two stacks have room for the next opcode. -/
  roomy : ∀ (lt : w.pos < j.ctx.script.length) (t : Token) (rest : List UInt8),
    Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest) →
      Roomy j.pl w.st t.opcode

variable {j : Job} {w : Turn} {link : Word} {m heap : Memory} {cost : Nat}

/-- The frame of the loop survives a stretch. -/
theorem Holding.stretch (k : Holding link j.pl.vm w.a.sp m) (h : Primed (j.under 256) w m)
    (top : 48 ≤ w.a.top) (spent : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) :
    Holding link j.pl.vm w.a.sp heap :=
  ⟨(h.stretch_word (off := 32) (n := 8) spent (.inr (by decide)) (by omega)).trans k.1,
    (h.stretch_word (off := 40) (n := 8) spent (.inr (by decide)) (by omega)).trans k.2⟩

end BtcLean.Impl.ISA.X86.Loop
