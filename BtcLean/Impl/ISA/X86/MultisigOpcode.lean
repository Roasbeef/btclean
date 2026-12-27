import BtcLean.Impl.ISA.X86.MultisigLinked
import BtcLean.Impl.ISA.X86.MultisigRun

/-!
  # A call of btcd's x86-64 opcodeCheckMultiSig

  The caller enters the opcode with a CALL. The theorem states the result for
  the caller: the registers, the main stack and the places that may differ.

  Checked claims:
  * Every call returns to the caller with the answer of the Script rule for
    OP_CHECKMULTISIG.
  * Apart from the runtime only the length of the stack, the number of
    operations, the slot of the answer and the argument slots change.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext ScriptError)
open BtcLean.Script.ScriptNum (decode)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Call Signs)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (multisigAnswer)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {C : Word → Prop}
  {depth d index fee shaFee checkFee askFee wireFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script : List UInt8} {start : Memory} {s : State}

/-- The argument slots of the caller, seen from the frame of the opcode. -/
theorem slots_above (sp : Word) : sp - word 592 + word 600 = sp + 8 := by
  simp only [word]
  bv_decide

/-- What the opcode returns for an answer of the Script rule. The operands are
gone, and the answer has their place. -/
def Returned (p : Permissions) (H : GoHeap) (c : Call) (answer : Except ScriptError Bool)
    (s t : State) : Prop :=
  match answer with
  | .ok bit => t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ readLE t.mem (c.vm + 296) 8 = word (c.below + 1) ∧
      readLE t.mem (c.vm + 376) 8 = word (c.ops + c.keys.length) ∧
      OpCheckSig.Pushed p H bit (StackPush.slot c.main c.below) s.mem t.mem
  | .error _ => t.regs 0 ≠ 0

/-- Every call of opcodeCheckMultiSig returns what the Script rule says. The
script code is the script after the last executed OP_CODESEPARATOR, and it must
parse, as btcd's engine checks before it runs a script. The memory holds the
spending transaction. -/
theorem checkMultiSig_run
    (enter : GoEnter p H depth 48 here btcdAMD64OpCheckMultiSig I start s)
    (calls : OpCheckSig.Calls p lib H d fee shaFee checkFee askFee I start C)
    (image : Image p I start) (deep : 1536 + d ≤ depth) (at_ : s.regs 6 = c.vm)
    (thread : s.regs 14 = c.thread) (back : readLE s.mem (s.regs 4) 8 = c.back)
    (env : Env p I c cur index flags script start C)
    (lent : ∀ q ∈ gaps c.vm, GoOwned p H ⟨s.regs 4, depth, 48⟩ I q.1 q.2 s.mem)
    (items : readLE s.mem (c.vm + 296) 8 = word (c.below + c.items.length))
    (count : readLE s.mem (c.vm + 376) 8 = word c.ops)
    (total : decode c.total.bytes = c.keys.length ∧ c.total.bytes.length ≤ 4)
    (need : decode c.need.bytes = c.sigs.length ∧ c.need.bytes.length ≤ 4)
    (signs : Signs ctx c index start)
    (segwit : c.witness = true → SegwitGiven p lib H d wireFee I ctx c.vm start ∧
      ¬WitnessScriptCode.KeyHash (script.drop cur.sep))
    (parses : Spend.Parses (script.drop cur.sep))
    (cached : writerAssert.Cached p H s.mem)
    (room : multisigCost H fee (DoubleHash.cost H shaFee) checkFee wireFee c
      (script.drop cur.sep) start ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Returned p H c (multisigAnswer flags ctx c.version (script.drop cur.sep) c.dummy.bytes
        (c.sigs.map Item.bytes) (c.keys.map Item.bytes)) s t ∧
      GoEffect p writerAssert H (s.regs 4) (written c ++ [(s.regs 4 + 8, 40)])
        (multisigCost H fee (DoubleHash.cost H shaFee) checkFee wireFee c (script.drop cur.sep)
          start) s.mem t.mem) s := by
  obtain ⟨D, rfl⟩ : ∃ D, depth = 592 + D := ⟨depth - 592, by omega⟩
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := D) (rs := written c) enter
    le_rfl (by decide)
  have canonical : c.back.toNat < 2 ^ 47 := back ▸ enter.canonical
  subst down
  rw [thread, back] at close
  rw [thread] at run b
  rw [back] at b
  have h : Paused p H I (s.regs 4 - word 592) D c start s.mem (c.below + c.items.length) c.ops 0
      [(592, 8, c.back)] s.mem :=
    ⟨⟨b.kept, .refl⟩, fun q mem => (lent q mem).callee (k := 592) enter.frame le_rfl
      (show 640 ≤ 592 + 48 by decide), items, count⟩
  refine (h.run env (needs_linked calls image (by omega)) canonical run at_ total need signs
    (fun kind => ⟨⟨d, by omega, (segwit kind).1⟩, (segwit kind).2⟩) parses cached
    room).mono fun t out => ?_
  revert out
  cases multisigAnswer flags ctx c.version (script.drop cur.sep) c.dummy.bytes
      (c.sigs.map Item.bytes) (c.keys.map Item.bytes) with
  | error err =>
    intro out
    have ⟨back, effect⟩ := close (out.stage.widen fun r mem => .tail _ mem) out.run
    exact ⟨back, out.some, effect⟩
  | ok bit =>
    intro out
    have run := out.run
    rw [slots_above, ← back, ← thread] at run
    exact ⟨run, ⟨out.nil.1, out.nil.2, out.items, out.count, out.top⟩,
      out.stage.finish enter (Nat.le_add_right _ _)⟩

end BtcLean.Impl.ISA.X86.Multisig
