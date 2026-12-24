import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceCurrent
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceContext

/-!
  # Opcode position and inherited stack depth on RV64

  EvalScript restarts the opcode position at zero when it starts
  scriptPubKey. The main stack can still hold items from scriptSig.

  Checked claims:
  * For a sequence started empty, the position is the stack depth.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The position counts pushes in this invocation alone. The stack
also contains every item inherited from the preceding script. -/
structure Position (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (r : Nat → Word) (m : Memory) (items : Items) (array : Word) (count : Nat)
    (buf : Word) (cap : Nat) (cursor : Word) (s : State) (index : Nat) : Prop where
  /-- The caller and position registers have their exact values. -/
  regs : Registers r sp stop index s.regs
  /-- The frame and external live data are intact. -/
  frame : Stable p live base sp guard canary r m s.mem
  /-- The caller stack and reader occupy separate storage. -/
  stack : Store p live s.mem (r 10) items array count buf cap
  /-- The reader retains its allocation even if the new data are shorter. -/
  vector : ∃ last, Output.Header s.mem (sp + 312) buf last (buf + word cap)
  /-- The next cursor is recorded in the actual interpreter slot. -/
  cur : readLE s.mem (sp + 208) 8 = cursor
  /-- The live executable images are still mapped. -/
  images : Images p live m s.mem
  /-- The interpreter runs under the base signature version. -/
  version : s.regs 21 = 0

/-- Each push from an empty stack increments both counters once. -/
theorem Current.position
    (h : Current p live base sp guard canary stop r m items array count buf cap cursor s) :
    Position p live base sp guard canary stop r m items array count buf cap cursor s items.length :=
  ⟨h.regs, h.frame, h.stack, h.vector, h.cur, h.images, h.version⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
