import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The frame of btcd's RV64 opcodeCheckMultiSig

  The opcode has a frame of 600 bytes. Its argument slots follow, so that it
  uses 648 bytes from its stack pointer. The engine has 440 bytes.

  Checked claims:
  * A store to the frame leaves every field of the engine alone.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- The opcode is loaded, and it may use its frame and read its engine. -/
structure Seat (p : Permissions) (sp vm : Word) (m : Memory) : Prop where
  /-- The code is loaded. -/
  image : Mapped btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig m
  /-- The code is executable. -/
  run : TextAccess p btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig.size
  /-- The frame can be read. -/
  read : Span p.readable sp 648
  /-- The frame can be written. -/
  write : Span p.writable sp 648
  /-- The frame is aligned. -/
  align : sp.toNat % 8 = 0
  /-- The engine can be read. -/
  engine : Span p.readable vm 440
  /-- The engine is aligned. -/
  lined : vm.toNat % 8 = 0
  /-- The engine lies outside the frame. -/
  apart : DisjointRead sp 648 vm 440

set_option hygiene false in
/-- Start a block at the given offset of the opcode. The numbers are the start
and the length of the region that the block decodes. -/
macro "enter_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64OpCheckMultiSig $start $len).property seat.image
    seat.run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

set_option hygiene false in
/-- Run through the loads and stores of the frame with these known words. -/
macro "piece_run " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  frame_run mapped ex seat.read seat.write seat.align [stack, seat.apart.skip, $facts,*])

end BtcLean.Impl.ISA.RV64.Multisig
