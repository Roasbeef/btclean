import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.MultisigOperand
import BtcLean.Impl.ISA.RV64.RecordCursorFits
import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Impl.ISA.StackPush
import BtcLean.Impl.ISA.X86.LegacyRun
import BtcLean.Impl.ISA.X86.MultisigBase

/-!
  # The inputs of btcd's opcodeCheckMultiSig on x86-64

  The opcode and its callees read the operands, the script and the transaction
  inside the engine. These bytes stay the same until the opcode pushes its
  answer. The opcode writes two words of the engine, the depth of the main
  stack and the number of operations, and no input contains them.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The inputs of the opcode with their values in the memory `start`. The
signature cache of the engine is one that `C` allows. -/
structure Env (p : Permissions) (I : Word → Prop) (c : Call) (cur : Cursor) (index : Nat)
    (flags : Script.Flags) (script : List UInt8) (start : Memory)
    (C : Word → Prop := (· = 0)) : Prop
    extends Base p I c start where
  /-- The script flags. -/
  flags : readLE start c.vm 4 = Spend.flagWord flags
  /-- The signature cache is one that `C` allows. -/
  cache : C (readLE start (c.vm + 88) 8)
  /-- The signed input. -/
  index : readLE start (c.vm + 72) 8 = word index
  /-- The scripts of the engine. -/
  scripts : readLE start (c.vm + 128) 8 = cur.table ∧
    readLE start (c.vm + 136) 8 = word cur.count
  /-- The current script and the last separator. -/
  place : readLE start (c.vm + 152) 8 = word cur.index ∧
    readLE start (c.vm + 168) 8 = word cur.sep
  /-- The slice record of the current script. -/
  record : Span (Seen p I) cur.record 24 ∧ readLE start cur.record 8 = cur.text ∧
    readLE start (cur.record + 8) 8 = word script.length ∧
    readLE start (cur.record + 16) 8 = word cur.cap
  /-- The bytes of the script. -/
  code : Span (Seen p I) cur.text script.length ∧ Stored cur.text script start
  /-- The transaction inside the engine. -/
  tx : Spans (Seen p I) start (c.vm + 8)
  /-- Its scripts fit their capacities, and it is shorter than 1 GiB. -/
  sized : Sized start (c.vm + 8)
  /-- The slots of the operands on the main stack. -/
  rows : ∀ i x, c.items[i]? = some x →
    Span (Seen p I) (StackPush.slot c.main (c.below + i)) 24 ∧
      SliceAt start (StackPush.slot c.main (c.below + i)) x.ptr (word x.bytes.length) (word x.cap)
  /-- The operands. -/
  items : ∀ x ∈ c.items, x.At p I start
  /-- The lowest slot can be written. -/
  target : Span p.writable (StackPush.slot c.main c.below) 24
  /-- It lies outside the engine, the code of the opcode, the flag of the write
  barrier and the stack bound. -/
  outside : ∀ t ∈ [(c.vm, 440), (btcdAMD64OpCheckMultiSigBase, btcdAMD64OpCheckMultiSig.size),
    (btcdAMD64Barrier, 4), (c.thread + 16, 8)],
      DisjointRead (StackPush.slot c.main c.below) 24 t.1 t.2
  /-- The limits of the current script. -/
  fits : cur.Fits script
  /-- The script length is in the range of the byte routines. -/
  small : script.length < 2 ^ 31
  /-- The number of keys and the number of signatures. -/
  counts : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length
  /-- The limit of the operations of a script. -/
  ops : c.ops + c.keys.length ≤ 201
  /-- The array of the main stack has room for the items. -/
  height : c.below + c.items.length ≤ c.rows ∧ c.rows < 2 ^ 31

/-- An operand of the full stack. -/
theorem Env.operand {p : Permissions} {I : Word → Prop} {C : Word → Prop} {c : Call} {cur : Cursor}
    {index i : Nat}
    {flags : Script.Flags} {script : List UInt8} {start : Memory} {x : Item}
    (env : Env p I c cur index flags script start C) (at_ : c.items[i]? = some x) :
    ISA.Multisig.Operand p I c.main start (c.below + i) x := by
  have := (List.getElem?_eq_some_iff.mp at_).1
  have := env.height
  exact ⟨by omega, (env.rows i x at_).1, (env.rows i x at_).2,
    env.items x (List.mem_of_getElem? at_)⟩

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g x : Word} {I : Word → Prop}
  {C : Word → Prop} {n : Nat}
  {start m : Memory}

/-- An input can be read during the whole opcode. -/
theorem seen_reads (f : GoFrame p H a g I start m) (h : Seen p I x) : Reads p H a m x :=
  ⟨h.1, f.safe x h.2, f.off x h.2⟩

/-- A range of inputs is a slice of the opcode. -/
theorem seen_source (f : GoFrame p H a g I start m) (h : Span (Seen p I) x n) :
    Source p H a m x n := Reads.source (h.mono fun _ => seen_reads f)

end BtcLean.Impl.ISA.X86.Multisig
