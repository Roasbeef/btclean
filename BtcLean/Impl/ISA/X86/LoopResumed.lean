import BtcLean.Impl.ISA.LoopRedeemRow
import BtcLean.Impl.ISA.X86.LoopHalted

/-!
  # The loop at the redeem script on x86-64

  Checked claims:
  * This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The list at `new` has the redeem script `x` as its third entry, and the other items of the
saved stack are on the main stack. The loop calls Step for the first opcode of the redeem
script. If this script is empty, then the engine is done. The memory was `m` at the end of the
output script. -/
structure Resumed (j : Job) (w : Turn) (link new : Word) (x : Item) (rest : List Item)
    (spare : Nat) (m : Memory) (t : State) : Prop where
  /-- The state at the end of the output script. -/
  ready : Ready (j.under 256) w m
  /-- The list is a new object. -/
  free : ∀ i < 96, ¬j.H.live m (new + word i)
  /-- It is aligned. -/
  lined : new.toNat % 8 = 0
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem
  /-- The heap that is left. -/
  room : x.bytes.length * j.fee + spare ≤ j.H.room t.mem
  /-- The place in the loop. The new list has a free row. -/
  place : (x.bytes = [] ∧ Halted j w link [] rest m t) ∨
    (x.bytes ≠ [] ∧ Round (j.relist new 3 2 x.ptr x.cap x.bytes)
        (w.start (Hits (new, 72)) (rest.map Item.bytes) 0 spare) link t ∧
      Spare (j.relist new 3 2 x.ptr x.cap x.bytes)
        (w.start (Hits (new, 72)) (rest.map Item.bytes) 0 spare) 4 t.mem)

end BtcLean.Impl.ISA.X86.Loop
