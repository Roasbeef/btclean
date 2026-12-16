import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireMessage
import BtcLean.Impl.ISA.RV64.ExecuteWireSecond

/-!
  # The reached RV64 incremental digest request

  Checked claims:
  * The measured receiver and nil slice enter the installed Sum method.
  * The actual caller supplies the receiver and spill permissions and stack guard.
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

/-- An empty-prefix request on the selected signing digest. -/
structure WireSumRequest (baseMem : Memory) (bytes : List UInt8) (s : State) : Prop where
  /-- The driver and digest code and caller slots remain live. -/
  ready : WireWriter s.mem bytes
  /-- The return links and result pointer survive. -/
  support : WriterSupport baseMem s.mem
  /-- The selected method is the linked incremental Sum. -/
  pc : s.pc = btcdRV64ShaSumBase
  /-- Its continuation is the next SHA call. -/
  link : s.regs 1 = btcdRV64DoubleHashRawBase + 188
  /-- The original stack and goroutine enter the method. -/
  caller : s.regs 2 = driverSP ∧ s.regs 27 = 0x6000
  /-- The loaded receiver is the original digest allocation. -/
  ptr : s.regs 10 = hashPtr
  /-- There are no initial output bytes or backing capacity. -/
  empty : s.regs 11 = 0 ∧ s.regs 12 = 0 ∧ s.regs 13 = 0
  /-- The caller owns a readable digest record. -/
  input : Span permissions.readable (s.regs 10) 120
  /-- The caller supplies the aligned guard read. -/
  guard : DataAccess permissions.readable (s.regs 27 + 16) 8
  /-- The actual guard allows the 224-byte frame. -/
  room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2 + -96).toNat ∧
    0x7000 + 224 ≤ (s.regs 2).toNat
  /-- Lower scratch and all four spill words are writable. -/
  space : Span permissions.writable 0x7000 ((s.regs 2).toNat - 0x7000) ∧
    Span permissions.writable (s.regs 2 + 8) 32 ∧ (s.regs 2).toNat % 8 = 0

/-- The actual callback return reaches Sum with all 120 bytes of the
earlier receiver, a zero-length prefix and the reached +188 link. -/
theorem MessageReady.sum (state : MessageReady baseMem prior v) :
    ∃ s, CheckedTrace permissions v s ∧ WireSumRequest baseMem prior s ∧ s.mem = v.mem := by
  have img := SigningSerial.driver state.ready.linked
  have jump := state.ready.methods.shaSumTrampoline
  obtain ⟨s, call, pc, link, sp, thread, addr, obj, len, cap, mem⟩ :=
    wireSum (r := v.regs) img.1 img.2.1 jump.1 jump.2.1
      (by rw [state.caller.1]; exact ⟨by decide, readable (by decide)⟩)
  rw [← state.pc] at call
  have top := sp.trans state.caller.1
  have gor := thread.trans state.caller.2
  rw [state.caller.1, state.support.digest] at addr
  refine ⟨s, call, ⟨mem.symm ▸ state.ready, mem.symm ▸ state.support, pc, link,
    ⟨top, gor⟩, addr, ⟨obj, len, cap⟩, ?_, ?_, ?_, ?_⟩, mem⟩
  · rw [addr]; exact readable (by decide)
  · rw [gor]; exact ⟨by decide, readable (by decide)⟩
  · rw [mem, top, gor, state.ready.guard]; decide
  rw [top]
  exact ⟨writable (by decide) (by decide), writable (by decide) (by decide), by decide⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
