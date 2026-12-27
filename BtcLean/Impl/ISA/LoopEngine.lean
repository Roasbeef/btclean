import BtcLean.Impl.ISA.LoopPlace
import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Script.Interpreter.Context

/-!
  # The fixed fields of btcd's engine during one script

  No opcode changes these fields. They give the script flags, the arrays of the
  two stacks, the current script and the mode of the script.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context SigVersion)

/-- An opcode that also occurs in a script before the witness program runs. The
field for the witness program is then in use already, although the script runs
under the legacy rules. These opcodes are the pushes, OP_HASH160 and OP_EQUAL,
and none of them reads the field. -/
def Bare (op : UInt8) : Prop := op.toNat ≤ 96 ∨ op = 0x87 ∨ op = 0xa9

/-- How the engine marks the rules of the current script. -/
def Mode (m : Memory) (pl : Place) (op : UInt8) : SigVersion → Prop
  | .base => pl.tap = 0 ∧ (readLE m (pl.vm + 392) 8 = 0 ∨ Bare op)
  | .witnessV0 => pl.tap = 0 ∧ readLE m (pl.vm + 392) 8 ≠ 0 ∧ readLE m (pl.vm + 384) 8 = 0
  | .tapscript => pl.tap ≠ 0 ∧ readLE m (pl.vm + 392) 8 ≠ 0 ∧ readLE m (pl.vm + 384) 8 = 1

/-- The fixed fields of the engine and the current script. -/
structure Engine (p : Permissions) (I : Word → Prop) (ctx : Context) (pl : Place) (m : Memory) :
    Prop where
  /-- The engine and the two arrays are aligned. -/
  lined : pl.vm.toNat % 8 = 0 ∧ pl.main.toNat % 8 = 0 ∧ pl.alt.toNat % 8 = 0
  /-- The engine can be read. -/
  read : Span p.readable pl.vm 440
  /-- It can be written. The stack methods of btcd also store some fixed words,
  with the same values. -/
  write : Span p.writable pl.vm 440
  /-- The fixed words are inputs. -/
  fixed : ∀ r ∈ fixedWords pl.vm, Span I r.1 r.2
  /-- The script flags. -/
  flags : readLE m pl.vm 4 = Spend.flagWord ctx.flags
  /-- The array and the capacity of the main stack. -/
  main : readLE m (pl.vm + 288) 8 = pl.main ∧ readLE m (pl.vm + 304) 8 = word pl.rows
  /-- The main stack has at least the rows that btcd gives it at first. Step adds the depths
  of the two stacks as 32-bit numbers. -/
  wide : 1003 ≤ pl.rows ∧ pl.rows + 1000 < 2 ^ 31
  /-- The array and the capacity of the altstack. -/
  alt : readLE m (pl.vm + 320) 8 = pl.alt ∧ readLE m (pl.vm + 336) 8 = word 1000
  /-- Numbers need not have their minimal encoding. -/
  lax : readLE m (pl.vm + 312) 1 = 0 ∧ readLE m (pl.vm + 344) 1 = 0
  /-- The list of scripts. -/
  scripts : readLE m (pl.vm + 128) 8 = pl.table ∧ readLE m (pl.vm + 136) 8 = word pl.count
  /-- The index of the current script. -/
  index : readLE m (pl.vm + 152) 8 = word pl.index ∧ pl.index < pl.count
  /-- The slice record of the current script. -/
  record : Span (Seen p I) (pl.table + word (24 * pl.index)) 24 ∧
    SliceAt m (pl.table + word (24 * pl.index)) pl.text (word ctx.script.length) (word pl.cap)
  /-- The script fits its slice, and its positions are 32-bit numbers. -/
  size : ctx.script.length ≤ pl.cap ∧ pl.cap < 2 ^ 63 ∧ ctx.script.length < 2 ^ 31
  /-- The bytes of the current script. -/
  code : Span (Seen p I) pl.text ctx.script.length ∧
    ∀ i (h : i < ctx.script.length), m (pl.text + word i) = ctx.script[i].toBitVec
  /-- The record of the script path. -/
  tap : readLE m (pl.vm + 424) 8 = pl.tap

/-- The number of the rows is a 32-bit number. -/
theorem Engine.short {p : Permissions} {I : Word → Prop} {ctx : Context} {pl : Place} {m : Memory}
    (h : Engine p I ctx pl m) : pl.rows < 2 ^ 31 := by
  have := h.wide.2
  omega

end BtcLean.Impl.ISA.Loop
