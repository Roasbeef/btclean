import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanReady

/-!
  # The one-byte allocation on matching EQUALVERIFY

  The copied key was previously replaced by the digest. After
  both comparison operands are deleted, that slot is available
  again. Nothing is allocated for false.

  Checked claims:
  * The one-byte destination is fresh with respect to the full
    array, both inherited items, the reader and the fixed globals.
  * The actual comparison paths rejoin with both caller frames.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

/-- The same comparison state leads to allocation or a null
pointer, while the supplied script, caller and initialized globals survive. -/
structure AtBoolean (hash signature key : List UInt8) (array ptr address : Word)
    (u alloc : State) : Prop where
  /-- Both routes converge on the common header initialization. -/
  via : ∃ w, Selected (decide (Hash160.hash160 key = hash)) array u w ∧
    BooleanReady (decide (Hash160.hash160 key = hash)) array w alloc
  /-- On the matching route the returned byte is from a fresh slot. -/
  fresh : Hash160.hash160 key = hash →
    DataAllocation (releaseLive array [(ptr, signature), (address, key)])
      permissions (payload 2) 1
  /-- Global vector contents still agree with the initial state. -/
  globals : BooleanData alloc.mem
  /-- Both register save areas and the empty backup are unchanged. -/
  caller : Caller alloc.mem
  /-- The complete change to memory is confined to the slot and link. -/
  frame : SlotFrame array u.mem alloc.mem
  /-- The original script suffix is unconsumed. -/
  rest : Core.ScriptRange alloc.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both branches have the actual allocation result at +17955.
The fixed slot is available for one byte after retiring the digest. -/
theorem prepareBoolean {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ _ u => ∃ alloc,
        AtBoolean hash signature.data key.data array ptr address u alloc) := by
  apply (selectWithCaller seq pk size).extend
  intro array ptr address fresh call result target invoked out u site released
  rintro ⟨w, chosen, saved⟩
  obtain ⟨req, request⟩ := chosen.request site.prior released size
  obtain ⟨alloc, ready⟩ := request.prepare chosen
  have keep (a n) (span : Span live a n) (lo : DisjointRead (sp - 8) 8 a n) :
      readLE alloc.mem a n = readLE w.mem a n :=
    ready.frame _ _ lo ((released.stack.apart span).field 48 24 (by decide)).flip
  obtain ⟨_, _, _, pushed, _, handler⟩ := site.prior.1
  obtain ⟨source, _⟩ := handler.loaded size released.reads
  rw [← chosen.mem] at source
  have current : Source hash alloc.mem := source.after fun _ _ h =>
    keep _ _ h.1.1 (h.2.storeField 4096 8 (by decide))
  refine ⟨alloc, ⟨w, chosen, ready⟩, ?_, (current.globals size).1, ?_, ?_, ?_⟩
  · intro _
    rw [pushed.1]
    have room := (released.earlier.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
    exact room.payloadFresh access (by simp) (by decide)
  · exact saved.after fun _ _ span gap _ _ _ => keep _ _ span (gap.storeField 4096 8 (by decide))
  · rw [← chosen.mem]
    exact ready.frame
  apply released.rest.after
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have eq := keep (data + 24 + word 0) 1 (held (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [chosen.mem, Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
