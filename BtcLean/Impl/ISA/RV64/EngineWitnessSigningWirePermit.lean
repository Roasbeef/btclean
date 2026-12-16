import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireBounds

/-!
  # Access to the RV64 signing script payload

  Checked claims:
  * Selected payload bytes lie in the original script or its compacted buffer.
  * Empty slices require no address or read permission.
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

private theorem emptySource (a : Word) (k : Nat) : DisjointRead a k 0 0 :=
  fun _ h => by omega

/-- The triggered write uses the actual script bytes. A nil slice
demands no source byte, while the selected slice is separately proved
readable and disjoint from the receiver and the two scratch areas. -/
theorem PayloadCall.request (call : PayloadCall baseMem tx i h sig method ptr n prior u)
    (room : prior.length + call.live.held.item.scriptSig.code.val.length < 2 ^ 64) :
    ShaWriteRequest (btcdRV64WriteVarBytesBufBase + 116) prior
      call.live.held.item.scriptSig.code.val u := by
  obtain ⟨top, thread⟩ := call.caller
  have obj := call.args.1
  have ready := call.live.ready
  rcases call.slice with ⟨addr, len, cap⟩ | ⟨nil, len, cap⟩
  · refine ready.request call.pc call.ret top thread (by decide) (by decide) (by decide)
      obj ?_ ?_ ?_ ?_ call.bytes room
    · apply readable
      rw [addr, call.live.held.ctx.source]
      exact (Nat.add_le_add_left len _).trans (by split <;> decide)
    · rw [cap]; exact len
    · rw [addr, call.live.held.ctx.source]; split <;> decide
    have safe : DisjointRead hashPtr 120 (u.regs 11) 25 := by
      rw [addr, call.live.held.ctx.source]
      split <;> exact separate (by decide) (by decide) (by decide)
    exact fun j hj => safe j (hj.trans_le len)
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
  · rw [len, cap]
  all_goals rw [nil, len]; exact emptySource _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
