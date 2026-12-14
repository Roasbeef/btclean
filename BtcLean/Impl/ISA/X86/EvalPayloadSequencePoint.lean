import BtcLean.Impl.ISA.X86.EvalPayloadSequenceStack

/-!
  # One x86-64 interpreter position between pushes

  The opcode position counts executed pushes. The script cursor counts
  encoded bytes. The reader's end pointer records the current payload
  length while its allocation can have a larger capacity.

  Checked claims:
  * The current cursor denotes the exact suffix of the original prevector.
  * Reader permissions and the original object remain available at reentry.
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

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

/-- The saved caller, current reader and stack at a checked interpreter PC. -/
structure Point (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp fs err ret stop array : Word) (count : Nat) (items : Items)
    (buf : Word) (cap : Nat) (pc cursor : Word) (n : Nat) (bytes : List UInt8)
    (t : State) : Prop where
  /-- Execution reached the given linked instruction. -/
  site : t.pc = pc
  /-- The interpreter's TLS base remains unchanged. -/
  tls : t.fsBase = fs
  /-- The frame and script registers still name the original objects. -/
  regs : Live sp (r 6) t.regs
  /-- The same caller can resume after evaluation. -/
  frame : Frame p live r m low sp fs err ret stop t.mem
  /-- The reader allocation is separate from the represented stack. -/
  storage : Stack p live t.mem array count items buf cap
  /-- The occupied end and allocation end agree with the represented stack. -/
  head : Output.Header t.mem (r 7) array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- The temporary vector retains the complete current payload. -/
  reader : Output.Holds t.mem (sp + 288#64) buf (buf + word cap) bytes
  /-- The byte cursor identifies the next unconsumed token. -/
  iter : readLE t.mem (sp + 184#64) 8 = cursor
  /-- The opcode position counts completed iterations. -/
  position : (readLE t.mem (sp + 108#64) 4).truncate 32 = BitVec.ofNat 32 n
  /-- The branch is active at every push. -/
  active : (readLE t.mem (sp + 112#64) 4).truncate 32 = -1

private theorem field (frame : Frame p live r m low sp fs err ret stop out)
    (region : Numeric.Outside live low (r 7) a n)
    (safe : Numeric.SeparateData r sp err a n) (i j : Nat) (fits : i + j ≤ n) :
    readLE out (a + word i) j = readLE m (a + word i) j :=
  (frame.prior _ _ (region.field i j fits) (safe.1.field i j fits)).trans
    (pending_read m (safe.2.field i j fits))

/-- The current frame retains the original script bytes and represented end pointer. -/
theorem Frame.script (frame : Frame p live r m low sp fs err ret stop out)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (env : Inputs p live m r base sp low fs err canary data bytes.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32) :
    EndAt out (r 6) stop ∧ ScriptRange out data stop bytes := by
  have view : ScriptRange out data stop bytes := by
    apply prog.view.after
    intro i hi
    have eq := field frame env.script prog.script i 1 hi
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have ptr : readLE out (r 6) 8 = readLE m (r 6) 8 := by
    simpa [word] using field frame object prog.object 0 8 (by decide)
  have storage : Storage out (r 6) data bytes.length := by
    unfold Storage
    erw [ptr, field frame object prog.object 28 4 (by decide)]
    exact prog.storage
  exact ⟨storage.endAt view, view⟩

/-- Restricting the reader to any suffix preserves the linked images,
guard and required access permissions. -/
theorem Frame.inputs (frame : Frame p live r m low sp fs err ret stop out)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (env : Inputs p live m r base sp low fs err canary data bytes.length)
    {offset : Nat} (fits : offset + k ≤ bytes.length) :
    Inputs p live out r base sp low fs err canary (data + word offset) k := by
  have key := env.copy.key
  exact env.forNext frame.mapped ((frame.prior _ _ ⟨key.1, key.2.2.2⟩ prog.caller.2.1).trans
    (pending_read m prog.caller.2.2.1)) fits

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
