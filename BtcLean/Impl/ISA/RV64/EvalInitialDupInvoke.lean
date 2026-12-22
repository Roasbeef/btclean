import BtcLean.Impl.ISA.RV64.EvalDupInvoke
import BtcLean.Impl.ISA.RV64.EvalInitialDupFrame

/-!
  # The OP_DUP helper call with a mixed input stack
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp slot buf ptr : Word} {r regs : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {limit : Word} {t : State} {bytes : List UInt8}
open Payload.Sequence (Incoming protect)
variable {stop guard canary : Word}

/-- The helper sees both the array it must grow and the exact
temporary source. The cursor and exit frame remain ready to use. -/
structure VectorCall (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (slot buf ptr : Word) (bytes : List UInt8) (r : Nat → Word) (m : Memory)
    (t : State) (items : StackItems.Items) (next : Word) : Prop where
  /-- The linked target is the full-stack helper. -/
  pc : t.pc = base + -0x4b752
  /-- The continuation reloads the temporary for deletion. -/
  link : t.regs 1 = base + 4752
  /-- The caller's stack object is the destination. -/
  stack : t.regs 10 = r 10
  /-- The insertion point is the end of the occupied array. -/
  endPtr : t.regs 11 = slot + word (24 * items.length)
  /-- The source is the local temporary. -/
  source : t.regs 12 = sp + 648
  /-- The call preserves the interpreter's live registers. -/
  regs : Live r sp t.regs
  /-- The end register still holds the script limit. -/
  last : t.regs 27 = stop
  /-- The cursor remains at the byte immediately after OP_DUP. -/
  cursor : readLE t.mem (sp + 208) 8 = next
  /-- The condition stack is empty. -/
  balanced : readLE t.mem (sp + 96) 8 = 0
  /-- The original saved registers and caller are available. -/
  exit : ∃ saved, ExitFrame p saved t.mem base sp guard canary r
  /-- The first script's items fill the original allocation. -/
  inherited : Incoming p live t.mem r items slot items.length
  /-- The temporary comes from the last occupied item. -/
  lastItem : items.getLast? = some (buf, bytes)
  /-- The inherited stack fits the original stack limit. -/
  limit : items.length ≤ 1000
  /-- The temporary is fresh even with the old array and data live. -/
  fresh : Heap.Fresh (protect live items slot items.length)
    p.readable p.writable 0 0 ptr bytes.length
  /-- The temporary holds the original bytes. -/
  item : Output.Holds t.mem (sp + 648) ptr (ptr + word bytes.length) bytes
  /-- Reads outside the frames and outputs retain their entry values. -/
  prior : Payload.CopiedReads live r sp m t.mem
  /-- All live code is still loaded. -/
  images : Payload.Sequence.Images p live m t.mem

end BtcLean.Impl.ISA.RV64.Eval.Dup
