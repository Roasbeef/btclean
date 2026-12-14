import BtcLean.Impl.ISA.X86.EvalPayloadTwo
import BtcLean.Impl.ISA.X86.StackCopyGrowthReturn

/-!
  # The interpreter’s stack after a second x86-64 insertion

  After the helper returns, the caller uses only the new array.
  The old header allocation may already have been overwritten.

  Checked claims:
  * A two-item stack at the next limit check retains both exact payloads.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old dest : Word} {cap : Nat}
  {loop invoke : State} {suffix : List UInt8}

/-- The stack has two live headers after the second helper return,
with the second push on top. The opcode position still names that
push until the interpreter runs its limit check. -/
structure Installed (p : Permissions) (live : Word → Prop)
    (base sp low fs err ret stop cursor dest ptr array address : Word)
    (cap : Nat) (r : Nat → Word) (bytes : List UInt8) (token : Script.Token)
    (m : Memory) (w : State) : Prop where
  /-- The checked return reaches the second limit check. -/
  pc : w.pc = base + 1094 + 1017
  /-- The thread base is unchanged. -/
  fsBase : w.fsBase = fs
  /-- RSP points to the interpreter frame. -/
  top : w.regs 4 = sp
  /-- The original frame pointer remains live. -/
  bp : w.regs 5 = sp + 1840
  /-- RBX names the stack object. -/
  stack : w.regs 3 = r 7
  /-- R12 still points to the script object. -/
  script : w.regs 12 = r 6
  /-- The interpreter remains mapped. -/
  text : Mapped base coreAMD64EvalScript w.mem
  /-- The linked reader remains mapped. -/
  getOp : Mapped (base + 0xd3b0) coreAMD64GetOp w.mem
  /-- The linked deallocator remains mapped. -/
  delete : Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete w.mem
  /-- The caller link, guard and register saves remain intact. -/
  saved : Retained p w.mem sp fs ret r
  /-- The reader references still point to the interpreter slots. -/
  refs : References w.mem sp
  /-- The saved error pointer is intact. -/
  slot : readLE w.mem (sp + 152#64) 8 = err
  /-- The interpreter is executing the base version. -/
  one : readLE w.mem (sp + 66#64) 1 = 1
  /-- The alternate stack is unallocated. -/
  alt : readLE w.mem (sp + 320#64) 8 = 0
  /-- Its end pointer is also null. -/
  endAlt : readLE w.mem (sp + 328#64) 8 = 0
  /-- The current conditional branch is active. -/
  active : (readLE w.mem (sp + 112#64) 4).truncate 32 = -1
  /-- No conditional is open. -/
  depth : (readLE w.mem (sp + 96#64) 4).truncate 32 = 0
  /-- Neither push charges the operation count. -/
  count : (readLE w.mem (sp + 100#64) 4).truncate 32 = 0
  /-- Only the first opcode position update has run. -/
  position : (readLE w.mem (sp + 108#64) 4).truncate 32 = 1
  /-- The saved policy bit is unchanged. -/
  policy : (readLE w.mem (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64
  /-- The saved signature version is still BASE. -/
  version : (readLE w.mem (sp + 168#64) 4).truncate 32 = 0
  /-- The local stack pointer slot still names the caller's object. -/
  main : readLE w.mem (sp + 160#64) 8 = r 7
  /-- The original end pointer is intact. -/
  last : readLE w.mem (sp + 144#64) 8 = stop
  /-- The second reader consumed the full encoding of the second token. -/
  cursor : readLE w.mem (sp + 184#64) 8 = cursor + word token.byteSize
  /-- The reader vector still holds the second push at the current capacity. -/
  reader : Output.Holds w.mem (sp + 288#64) dest (dest + word cap) token.data
  /-- The new array is full at depth two. -/
  header : Output.Header w.mem (r 7) array (array + 48) (array + 48)
  /-- The relocated first header names the original data. -/
  first : Output.Holds w.mem array ptr (ptr + word bytes.length) bytes
  /-- The last header names the new payload allocation. -/
  second : Output.Holds w.mem (array + 24) address (address + word token.data.length) token.data
  /-- Live reads outside the stack and helper frames retain the initial writes. -/
  prior : ∀ a n, Numeric.Outside live low (r 7) a n → DisjointRead sp 1848 a n →
    readLE w.mem a n = readLE (pending err (r 9) m) a n

end BtcLean.Impl.ISA.X86.Eval.Payload
