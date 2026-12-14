import BtcLean.Impl.ISA.X86.EvalPayloadFullItems
import BtcLean.Impl.ISA.X86.EvalPayloadPairRun
import BtcLean.Impl.ISA.Core.StackItemsBuffer

/-!
  # The x86-64 interpreter’s successful push-sequence return

  The main stack owns its entire capacity and every payload in push
  order. Separate preservation of executable text covers addresses
  excluded from the caller's general data-frame postcondition.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

/-- The interpreter restores its caller, leaves the chronological stack
with the stated allocation and preserves all protected code. -/
def Sequence.Success (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp low fs err ret array : Word) (count : Nat) (items : Items)
    (m : Memory) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
    Output.Header t.mem (r 7) array (array + word (24 * items.length))
      (array + word (24 * count)) ∧
    items.length ≤ count ∧ Appended p live t.mem array count items ∧
    Numeric.Effects live r low sp err m t.mem ∧
    ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code m →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code t.mem

end BtcLean.Impl.ISA.X86.Eval.Payload
