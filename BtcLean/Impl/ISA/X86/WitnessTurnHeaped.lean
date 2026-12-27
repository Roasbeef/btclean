import BtcLean.Impl.ISA.X86.LoopHeadless
import BtcLean.Impl.ISA.X86.WitnessStartStowed
import BtcLean.Impl.ISA.X86.WitnessTurnStart

/-!
  # Step after verifyWitnessProgram has put many items on the main stack on x86-64

  This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessStart (Stowed)

/-- The program has started its script, which has a stack of any size. Step is at the place where
all cases of the end of a script meet. The memory was `m` at the end of the script before. The
header of the main stack may have changed, so it is no input here. -/
structure Heaped (j : Job) (w : Turn) (v : View) (o : Nat → Word) (new : Word) (limit : Nat)
    (text : Word) (room : Nat) (script : List UInt8) (rest : List Item) (table : Word)
    (cap cost : Nat) (m : Memory) (t : State) : Prop where
  /-- The place in Step. -/
  run : Runs (step + word 1220) (w.a.sp - word 248) w.g t
  /-- The engine. -/
  self : t.regs 2 = j.pl.vm
  /-- The frame of Step. -/
  kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) (headless j.pl.vm w.I) m
    t.mem (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) o) 0 t.mem
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (v.setup.rows ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m t.mem
  /-- The script and its stack. -/
  stowed : Stowed j.p j.H (headless j.pl.vm w.I) j.pl.vm j.pl.main v.setup new limit text room
    script rest table cap m t.mem

end BtcLean.Impl.ISA.X86.WitnessTurn
