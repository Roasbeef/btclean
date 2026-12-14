import BtcLean.Impl.ISA.X86.EvalPayloadReturn
import BtcLean.Impl.ISA.X86.EvalNopStart

/-!
  # The live x86-64 frame after a nonempty push

  The linked reader can overwrite its vector and two references.
  The copied stack element, loop fields and caller reads survive.

  Checked claims:
  * The copy helper preserves the original reader bytes.
  * Advancing the position preserves both allocated vectors.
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


/-- The state to retain across a reader call. The cursor, opcode
and temporary data vector are the reader's mutable outputs. -/
structure LoopFrame (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp fs err ret stop fresh ptr : Word) (bytes : List UInt8)
    (out : Memory) : Prop where
  /-- The return address, saves and thread guard survive. -/
  saved : Retained p out sp fs ret r
  /-- The three output references still name the interpreter fields. -/
  refs : References out sp
  /-- There are no pending conditionals. -/
  depth : (readLE out (sp + 96#64) 4).truncate 32 = 0
  /-- A push does not increment the operation count. -/
  count : (readLE out (sp + 100#64) 4).truncate 32 = 0
  /-- The first push advances the opcode position once. -/
  position : (readLE out (sp + 108#64) 4).truncate 32 = 1
  /-- The conditional branch is active. -/
  active : (readLE out (sp + 112#64) 4).truncate 32 = -1
  /-- The saved policy bit is unchanged. -/
  policy : (readLE out (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64
  /-- The cursor comparison uses the original end pointer. -/
  last : readLE out (sp + 144#64) 8 = stop
  /-- The saved status pointer is intact. -/
  slot : readLE out (sp + 152#64) 8 = err
  /-- The loop uses the original main stack. -/
  stack : readLE out (sp + 160#64) 8 = r 7
  /-- The caller selected base evaluation. -/
  version : (readLE out (sp + 168#64) 4).truncate 32 = 0
  /-- The saved version test succeeded. -/
  one : readLE out (sp + 66#64) 1 = 1
  /-- The alternate stack is unallocated. -/
  alt : readLE out (sp + 320#64) 8 = 0
  /-- The alternate stack is empty. -/
  endAlt : readLE out (sp + 328#64) 8 = 0
  /-- The main stack owns one element and has capacity one. -/
  header : Output.Header out (r 7) fresh (fresh + 24) (fresh + 24)
  /-- The item holds the exact nonempty push data. -/
  item : Output.Holds out fresh ptr (ptr + word bytes.length) bytes
  /-- The only other changes to live caller data are the initial writes. -/
  prior : ∀ a n, Numeric.Outside live low (r 7) a n → DisjointRead sp 1848 a n →
    readLE out a n = readLE (pending err (r 9) m) a n

/-- An allocated vector retains its bytes when a disjoint position
update leaves its three header words unchanged. -/
theorem holdsAfter {vec : Word}
    (h : Output.Holds m vec ptr (ptr + word bytes.length) bytes)
    (alloc : DataAllocation live p ptr bytes.length)
    (slot : Span live (sp + 108#64) 4)
    (gap : DisjointRead (sp + 108#64) 4 vec 24) :
    Output.Holds (increment m sp) vec ptr (ptr + word bytes.length) bytes := by
  have frame : Framed m (increment m sp) (sp + 108#64) 4 := fun _ _ away => away.read_store _ _
  exact ⟨h.1.after (fun i hi => frame _ _ (gap.field i 8 hi)),
    fun i hi => (frame.byte (alloc.apart slot).flip hi).trans (h.2 i hi)⟩

/-- The copied stack and reader allocation are disjoint, so the
helper's live reads preserve every byte of the temporary vector. -/
theorem copiedReader
    (env : Inputs p live m r base sp low fs err canary data k)
    (reader : DataAllocation live p buf bytes.length)
    (vec : Output.Holds heap (sp + 288#64) buf (buf + word bytes.length) bytes)
    (keep : Copied (withBuffer live buf bytes.length) low (r 7) heap out) :
    Output.Holds out (sp + 288#64) buf (buf + word bytes.length) bytes := by
  have old : Copied live low (r 7) heap out :=
    fun a n span => keep a n (span.mono (fun _ h => .inl h))
  refine ⟨vec.1.after ?_, ?_⟩
  · intro i hi
    rw [BitVec.add_assoc]
    apply old.slot env.reserved env.copy.depth
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  intro i hi
  have slot : Span live (low + 16) 112 := by simpa using env.copy.frame.field 0 112 (by decide)
  have same := keep _ 1 ((bufferLive reader).field i 1 (by omega))
    ((reader.apart slot).flip.field i 1 (by omega))
    ((reader.apart env.copy.output.1).flip.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  apply Eq.trans _ (vec.2 i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.X86.Eval.Payload
