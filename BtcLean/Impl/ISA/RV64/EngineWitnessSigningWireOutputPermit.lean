import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputSlice

/-!
  # The guarded RV64 output script write

  Checked claims:
  * No source access is required for a nil script.
  * Every original script has enough readable bytes and stays clear of SHA state.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The measured prefix and entire script fit the SHA counter. -/
theorem OutputHeld.scriptRoom (held : OutputHeld baseMem tx i h sig method ptr n m) :
    held.counted.length + held.item.scriptPubKey.code.val.length < 2 ^ 64 := by
  have len : (Codec.encode held.item.value).length = 8 := encodeBitVecLE_length _ _
  have bound := held.scriptBound
  have count := wireCountSize_bound held.item.scriptPubKey.code.val.length
  have := held.room
  rw [OutputHeld.counted, List.length_append, List.length_append, len,
    ← wireCountArgument m (lt_of_le_of_lt bound (by decide)), ShaReply.argument, List.length_ofFn]
  omega

private theorem emptyOutputSource (a : Word) (k : Nat) : DisjointRead a k 0 0 :=
  fun _ h => by omega

/-- The triggered write uses the actual script bytes. A nil slice
demands no source byte, while the original slice is separately proved
readable and disjoint from the receiver and the two scratch areas. -/
theorem OutputPayloadCall.request (call : OutputPayloadCall baseMem tx i h sig method ptr n prior u)
    (room : prior.length + call.live.held.item.scriptPubKey.code.val.length < 2 ^ 64) :
    ShaWriteRequest (btcdRV64WriteVarBytesBufBase + 116) prior
      call.live.held.item.scriptPubKey.code.val u := by
  obtain ⟨top, thread⟩ := call.caller
  have obj := call.args.1
  have ready := call.live.ready
  obtain ⟨cap, range⟩ := call.slice
  rcases range with ⟨lo, hi⟩ | ⟨nil, len⟩
  · refine ready.request call.pc call.ret top thread (by decide) (by decide) (by decide)
      obj (readable (hi.trans (by decide))) (by rw [cap]) (le_trans (by decide) lo)
        (separate (by decide) (hi.trans (by decide)) (.inr (hi.trans (by decide)))) call.bytes room
  refine ⟨call.pc, ready.methods.shaWrite, call.ret, top.symm ▸ (by decide :
    wireVariableSP.toNat % 8 = 0), thread, ?_, ?_, ?_, ?_, ?_, ?_, obj,
    bufferSpace (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_,
    obj.symm ▸ ready.stream, call.bytes, room⟩
  · rw [thread]; exact ready.guard
  · rw [thread]; exact ⟨by decide, readable (by decide)⟩
  · rw [top]; decide
  · rw [top]; decide
  · rw [top]; exact writable (by decide) (by decide)
  · rw [top]; exact writable (by decide) (by decide)
  · rw [nil, len]; exact readable (by decide)
  · rw [cap]
  all_goals rw [nil, len]; exact emptyOutputSource _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
