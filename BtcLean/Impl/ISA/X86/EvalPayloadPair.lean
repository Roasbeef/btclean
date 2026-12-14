import BtcLean.Impl.ISA.X86.EvalPayloadGrow

/-!
  # Reading both x86-64 items after relocation

  The old header remains valid until the sized delete. The caller
  can already read its contents at the beginning of the new array
  and the new payload immediately after them.

  Checked claims:
  * Both stack items and the reader retain their exact payloads.
  * The cursor, copy-helper link and interpreter frame survive.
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

open StackCopy (BeforeRelease)

/-- Between the relocation and the sized delete the main stack
still names the original singleton. Both elements are readable
in the new allocation. -/
def Pair (p : Permissions) (live : Word → Prop) (sp low fs err ret stop cursor dest : Word)
    (fresh ptr array address : Word) (cap : Nat) (r : Nat → Word)
    (bytes : List UInt8) (token : Script.Token) (m out : Memory) : Prop :=
  LoopFrame p live r m low sp fs err ret stop fresh ptr bytes out ∧
    readLE out (sp + 184#64) 8 = cursor + word token.byteSize ∧
    Output.Holds out (sp + 288#64) dest (dest + word cap) token.data ∧
    Output.Holds out array ptr (ptr + word bytes.length) bytes ∧
    Output.Holds out (array + 24) address (address + word token.data.length) token.data

/-- The checked copy and relocation preserve the first payload and
its newly copied header, the caller's cursor, original stack and
temporary vector, and the link returning to the interpreter. -/
theorem AtAppend.pair {array address : Word}
    (state : AtAppend p live (bias + coreAMD64EvalScriptBase) sp low fs err canary ret
      data stop cursor dest fresh ptr k cap r bytes token m u)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs (r 7) (r 6) (fresh + 24) heap u)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (reader : DataAllocation live p old bytes.length)
    (alloc : StackMove.Allocation (withBuffer live old bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live old bytes.length) fresh)
      p ptr bytes.length)
    (fits : token.data.length ≤ cap)
    (ready : BeforeRelease (appending live fresh ptr dest bytes.length cap)
      (bias + coreAMD64StackCopyBase) (low + 16) fs canary fresh array address 1 u.regs u.mem
      token.data t) :
    Pair p live sp low fs err ret stop cursor dest fresh ptr array address cap r bytes token
      m t.mem ∧ readLE t.mem (u.regs 4) 8 = bias + coreAMD64EvalScriptBase + 1094 + 1017 := by
  obtain ⟨env, _, _, frame, link, nextAt, _, buffer, vec⟩ := state
  obtain ⟨_, _, top, _, _, _, _, src, _⟩ := call
  obtain ⟨_, _, _, ⟨keep, _⟩, inserted, moved⟩ := ready
  have preserved : ReadKeeps (withStack live fresh ptr bytes.length) low sp u.mem t.mem :=
    fun a n span sep _ _ _ => keep _ _ (span.mono fun _ h => .inl h)
      (Output.narrow sep (by decide))
  have current := frame.after env safe reader alloc storage preserved
  have parent := (above env.copy.depth).storeField 16 112 (by decide)
  have outside := (buffer.apart (env.copy.frame.mono (fun _ h => .inl (.inl h)))).flip
  have prior (a : Word) (j : Nat) (span : Span live a j)
      (apart : DisjointRead (low + 16) 112 a j) :
      readLE t.mem a j = readLE u.mem a j :=
    keep _ _ (span.mono fun _ h => .inl (.inl (.inl h))) apart
  rw [src] at vec
  have elem : Output.Header t.mem array ptr (ptr + word bytes.length)
      (ptr + word bytes.length) := by
    simpa [word] using moved 0 (by decide) ptr (ptr + word bytes.length)
      (ptr + word bytes.length) (by simpa [word] using frame.item.1)
  refine ⟨⟨current, ?_, ⟨?_, ?_⟩, ⟨elem, current.item.2⟩, inserted⟩, ?_⟩
  · exact (prior _ _ (env.reserved.frame.field 184 8 (by decide))
      (parent.field 184 8 (by decide))).trans nextAt
  · apply vec.1.after
    exact fun i hi => prior _ _ ((env.reserved.frame.field 288 24 (by decide)).field i 8 hi)
      ((parent.field 288 24 (by decide)).field i 8 hi)
  · intro i hi
    exact (keep.byte (bufferLive buffer) (Output.narrow outside (by decide))
      (lt_of_lt_of_le hi fits)).trans (vec.2 i hi)
  · rw [top] at link ⊢
    have span := env.copy.frame.field 112 8 (by decide)
    have away := StackCopy.link_apart (low + 16)
    rw [BitVec.add_assoc] at span away
    exact (prior _ _ span away).trans link

end BtcLean.Impl.ISA.X86.Eval.Payload
