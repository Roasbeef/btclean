import BtcLean.Impl.ISA.RV64.EngineWitnessSigningPoolMethods
import BtcLean.Impl.ISA.RV64.ExecuteSerializerFields

/-!
  # The selected RV64 serializer receives from its initialized pool

  Checked claims:
  * The transaction caller supplies the measured guard and link.
  * The destination and channel arguments reach the actual receive method.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The transaction encoder reserves 160 bytes below the callback. -/
def serializerSP : Word := encoderSP - 160

/-- The actual linked channel call uses a local slice and the same
initialized channel supplied by the transaction fixture. -/
structure ReceiveCall (g k : State) : Prop where
  /-- The path starts at the selected transaction encoder. -/
  trace : CheckedTrace permissions g k
  /-- The trampoline reaches the nonblocking receive method. -/
  pc : k.pc = btcdRV64SelectRecvBase
  /-- The channel call returns to the encoder at +92. -/
  link : k.regs 1 = btcdRV64TxEncodeBase + 92
  /-- The encoder passes a pointer to the empty slice. -/
  dst : k.regs 10 = serializerSP + 128
  /-- The channel argument is loaded from the initialized global. -/
  arg : k.regs 11 = readLE g.mem btcdRV64BinarySerializer 8
  /-- The stack and goroutine registers belong to the encoder. -/
  caller : k.regs 2 = serializerSP ∧ k.regs 27 = 0x6000
  /-- The measured spills and zeroes are the complete memory effect. -/
  mem : k.mem = serializerHeap g.mem serializerSP g.regs

/-- Starting in the previously reached encoder, its guard, saved
arguments and actual channel load give the linked receive request. -/
theorem EncoderAt.request (enc : EncoderAt tx i h sig method ptr x f g)
    (pool : PoolImages g.mem) : ∃ k, ReceiveCall g k := by
  have code := enc.state.code
  rw [enc.call.pc] at code
  have jump := pool.selectRecvTrampoline
  have write : Span permissions.writable serializerSP 200 :=
    writable (by decide) (by decide)
  have safe : DisjointRead serializerSP 200 btcdRV64TxEncodeBase btcdRV64TxEncode.size :=
    separate (by decide) (by decide +kernel) (by decide)
  have apart : DisjointRead serializerSP 200 btcdRV64SelectRecvTrampolineBase
      btcdRV64SelectRecvTrampoline.size := separate (by decide) (by decide) (by decide)
  have top : g.regs 2 = serializerSP + 160 := enc.call.caller.1.trans (by decide)
  obtain ⟨a, start, pc, sp, gor, saved⟩ :=
    serializerStart code.1 code.2.1 safe write (by decide) top
      (by rw [enc.call.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [enc.call.caller.2, enc.state.guard, top]; decide)
  rw [← enc.call.pc] at start
  have frame : Framed g.mem a.mem serializerSP 200 := saved.symm ▸ serializerSaved_frame
  obtain ⟨k, run, entry, link, stack, thread, dst, channel, mem⟩ :=
    serializerReceive (frame.mapped safe code.1) code.2.1 safe write (by decide)
      (frame.mapped apart jump.1) jump.2.1 apart sp ⟨by decide, readable (by decide)⟩
  rw [← pc] at run
  rw [frame _ _ (separate (by decide) (by decide) (by decide))] at channel
  rw [saved] at mem
  exact ⟨k, start.trans run, entry, link, dst, channel,
    ⟨stack, thread.trans (gor.trans enc.call.caller.2)⟩, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
