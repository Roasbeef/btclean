import BtcLean.Impl.ISA.RV64.GrowList
import BtcLean.Impl.ISA.RV64.ParseAny
import BtcLean.Impl.ISA.RV64.SetStackAny

/-!
  # What Step needs for a redeem script on RV64

  Step parses the redeem script, adds it to the list of scripts and restores the
  saved stack. These steps need three functions of btcd and one runtime call.

  Checked claim: the opcode tables fit each script that can be read.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.SavedStack (RefillCode front)
open BtcLean.Impl.ISA.RV64.ScriptHash (ParseCode Tables)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (LiveTables)

/-- The code, the tables and the runtime calls for a redeem script. -/
structure RedeemCode (G : Ground) (lib : Library) : Prop where
  /-- checkScriptParses. -/
  parse : ParseCode G lib
  /-- The pointer to the opcode table. -/
  slot : Span G.I btcdRV64Slot 8 ∧ DataAccess G.p.readable btcdRV64Slot 8
  /-- The records of the opcodes. -/
  records : Span G.I btcdRV64OpcodesBase (256 * 32)
  /-- The flags of the success opcodes. -/
  hits : Span G.I btcdRV64SuccessBase 256
  /-- The tables hold the opcodes. -/
  live : LiveTables G.start btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- setStack. -/
  refill : RefillCode G.p lib G.H G.I G.start
  /-- The trampoline to growslice. -/
  growJump : Linked G.p G.I G.start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline)
  /-- growslice. -/
  growCode : Linked G.p G.I G.start (btcdRV64GrowSliceBase, btcdRV64GrowSlice)
  /-- The library serves it. -/
  grow : GrowsList G.p lib G.H
  /-- The type of a script in the list. -/
  type : Constant G.p G.I G.start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType)

variable {G : Ground} {lib : Library} {data : Word} {bytes : List UInt8}

/-- The tables for one script. -/
theorem RedeemCode.tables (code : RedeemCode G lib)
    (script : Span (Seen G.p G.I) data bytes.length) : Tables G.p G.I data bytes G.start where
  slot := code.slot.1
  records := code.records
  hits := code.hits
  live := code.live
  lookup i lt := by
    have table := code.parse.table
    have first := table.read 0
    refine ⟨code.slot.2, ?_, script.mono fun _ s => s.1, Spend.rvSlot (table.read _)
      (record_lined table.lined) (by decide) (by decide) (by decide)⟩
    refine ⟨Nat.mod_one _, ?_⟩
    have := front first (k := 1) (by decide)
    rwa [show Tokenizer.record btcdRV64OpcodesBase 0 = btcdRV64OpcodesBase by decide +kernel]
      at this

end BtcLean.Impl.ISA.RV64.Loop
