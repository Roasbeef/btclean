import BtcLean.Impl.ISA.X86.VerifyZeroKeyEncodingFields
import BtcLean.Impl.ISA.X86.VerifyItemEncodingArguments
import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingRequest
import BtcLean.Impl.ISA.X86.VerifyItemEncodingEither
import BtcLean.Impl.ISA.X86.VerifyItemEncodingReady
import BtcLean.Impl.ISA.X86.VerifyItemFindScan
import BtcLean.Impl.ISA.X86.VerifyItemFindReturn

/-!
  # The signature encoding call with an empty key

  The signature is checked before the key. An empty signature
  is always permitted and reads no byte.

  Checked claims:
  * The builder, scan and release lead to the actual check.
  * The key operand is the null second slot of the same array.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Encoding

set_option maxRecDepth 65536

variable {hash signature : List UInt8} {array : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable {origin target : State}

/-- All witnesses refer to the same original comparison and
to the same state at the signature encoding call. -/
structure ZeroKeyEncodingRequest (flags : Script.Flags) (hash signature : List UInt8)
    (origin target u first : State) : Prop where
  /-- The real push, deletion and deallocation route supplies this call. -/
  path : ∃ buffer last s t done out,
    ZeroKeyPushRoute flags hash signature buffer origin target u last ∧
    ItemEncodingReady hash signature [] (signatureSlot signature) 0 (Core.SequencePool.headers 4)
        buffer
      last s t done out first
  /-- The two vectors, status pointer and policy word are the handler's. -/
  input : ItemEncodingInput flags signature [] (Core.SequencePool.headers 4)
      (signatureSlot signature) 0 first
  /-- The empty key is the second vector of that same array. -/
  slot : first.regs 12 = Core.SequencePool.headers 4 + 24
  /-- The live caller retains the flag word, reader allocation and P2SH backup. -/
  caller : ZeroKeyCheckCaller flags signature origin first.mem
  /-- The saved registers, guard and link belong to the original helper. -/
  frame : EncodingFrame first.mem
  /-- The original loader still supplies the interpreter and its nested images. -/
  source : Source hash first.mem

/-- A matching push reaches the encoding call with its actual
input bytes and all retained data needed on the error path. -/
theorem ZeroKeyPushRoute.encoding
    (h : ZeroKeyPushRoute flags hash signature buffer origin target u last)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ first, ZeroKeyEncodingRequest flags hash signature origin target u first := by
  have keep := h
  obtain ⟨_, _, _, _, _, _, _, _, inv, built, caller, mask⟩ := h
  obtain ⟨s, t, scan⟩ := built.scan size limit
  obtain ⟨done, out, returned⟩ := scan.finish size limit
  obtain ⟨first, ready⟩ := returned.ready (flags := flags) size limit mask
  obtain ⟨input, slot, source⟩ := ready.input (flags := flags) size limit mask
  have saved := caller.after ready.keeps
  exact ⟨first, ⟨buffer, last, s, t, done, out, keep, ready⟩, input, slot, saved,
    ready.errorFrame inv built saved size limit, source⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
