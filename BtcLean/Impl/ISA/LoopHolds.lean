import BtcLean.Impl.ISA.LoopEngine
import BtcLean.Script.Interpreter.ExecState

/-!
  # The state of the Script rule in btcd's memory

  The Script rule describes a run by an execution state: two stacks, the open
  conditionals, the number of counted opcodes, the last OP_CODESEPARATOR and
  the signature budget. This module says how btcd's memory holds such a state.
  The memory layout is the same on both architectures.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState SigVersion)

/-- A stack of at most `limit` items. Its array starts at `array`, and the word
at `depth` holds the number of items. The bytes of the items are inputs. -/
def Stacked (p : Permissions) (I : Word → Prop) (m : Memory) (depth array : Word) (limit : Nat)
    (items : List Item) : Prop :=
  readLE m depth 8 = word items.length ∧ items.length ≤ limit ∧ Rows m array items ∧
    ∀ x ∈ items, x.At p I m

/-- The record of the script path in a tapscript: the position of the last
OP_CODESEPARATOR and the signature budget. -/
def TapHolds (p : Permissions) (I : Word → Prop) (tap : Word) (st : ExecState) (m : Memory) :
    SigVersion → Prop
  | .tapscript => tap.toNat % 8 = 0 ∧
      readLE m (tap + 24) 4 = ((st.codeSeparator.bind (·.tapPosition)).elim 0xffffffff
        (·.toBitVec.zeroExtend 64)) ∧
      readLE m (tap + 60) 4 = (BitVec.ofInt 32 st.validationWeight).zeroExtend 64 ∧
      (0 ≤ st.validationWeight ∧ st.validationWeight < 2 ^ 31) ∧
      Span (Seen p I) (tap + 64) 1 ∧ readLE m (tap + 64) 1 = 0
  | _ => True

/-- The memory `m` holds the execution state `st`. The array of the open
conditionals starts at `conds` and has `room` words. -/
structure Holds (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (ctx : Context)
    (pl : Place) (conds : Word) (room : Nat) (st : ExecState) (m : Memory) : Prop where
  /-- The routine may write all cells. -/
  owned : ∀ r ∈ cells pl conds room ctx.sigVersion, GoOwned p H a I r.1 r.2 m
  /-- The cells do not overlap. -/
  apart : (cells pl conds room ctx.sigVersion).Pairwise Apart
  /-- The loop may write the words that no opcode changes. -/
  still : ∀ r ∈ stillWords pl.vm, GoOwned p H a I r.1 r.2 m
  /-- They do not overlap the cells. -/
  clear : ∀ r ∈ stillWords pl.vm, ∀ q ∈ cells pl conds room ctx.sigVersion, Apart r q
  /-- The fixed fields. -/
  engine : Engine p I ctx pl m
  /-- The main stack. -/
  stack : ∃ items, st.stack = items.map Item.bytes ∧
    Stacked p I m (pl.vm + 296) pl.main pl.rows items
  /-- The altstack. -/
  altStack : ∃ items, st.altStack = items.map Item.bytes ∧
    Stacked p I m (pl.vm + 328) pl.alt 1000 items
  /-- The slice of the open conditionals. -/
  record : readLE m (pl.vm + 352) 8 = conds ∧
    readLE m (pl.vm + 360) 8 = word st.conditions.length ∧ readLE m (pl.vm + 368) 8 = word room
  /-- The open conditionals. -/
  conditions : conds.toNat % 8 = 0 ∧ st.conditions.length ≤ room ∧ room < 2 ^ 60 ∧
    Conds m conds st.conditions
  /-- The number of counted opcodes. -/
  count : readLE m (pl.vm + 376) 8 = word st.opCount ∧ st.opCount ≤ 201
  /-- The position after the last OP_CODESEPARATOR. -/
  separator : readLE m (pl.vm + 168) 8 = word (st.codeSeparator.elim 0 (·.byteAfter)) ∧
    st.codeSeparator.elim 0 (·.byteAfter) ≤ ctx.script.length
  /-- The record of the script path. -/
  tap : TapHolds p I pl.tap st m ctx.sigVersion

end BtcLean.Impl.ISA.Loop
