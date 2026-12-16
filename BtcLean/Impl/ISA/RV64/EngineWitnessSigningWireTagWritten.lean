import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagStore

/-!
  # The measured RV64 method bytes

  Checked claims:
  * The checked little-endian stores produce the four-byte codec of the original method.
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

/-- The entered method uses the four writable bytes obtained at the
linked allocation. The saved method and fast encoder links remain intact. -/
theorem TagMethod.write (call : TagMethod baseMem method prior k) :
    ∃ t, CheckedTrace permissions k t ∧ FastLive baseMem method prior t.mem ∧
      readLE t.mem (putSP + 0) 8 = btcdRV64BinaryFastBase + 1288 ∧
      t.pc = btcdRV64PutUint32Base + 86 ∧ t.regs 2 = putSP ∧ t.regs 27 = 0x6000 ∧
      ShaReply.argument t.mem tagPtr 4 = Codec.encode method.toUInt32 := by
  obtain ⟨s, start, live, link, pc, sp, gor, ptr, value⟩ := call.start
  have code := live.held.ready.pool.putUint32
  obtain ⟨t, stores, addr, top, thread, mem⟩ :=
    wireTagBytes code.1 code.2.1
      (by rw [ptr]; exact separate (by decide) (by decide +kernel) (by decide))
      (by rw [ptr]; exact live.held.fresh.2.1)
      (by rw [ptr]; exact live.held.fresh.2.2.1) value
  rw [← pc] at stores
  rw [ptr] at mem
  have frame : Framed s.mem t.mem tagPtr 4 := mem.symm ▸ versionBytes_frame _ _
  refine ⟨t, start.trans stores, live.tagged frame, ?_, addr, top.trans sp, thread.trans gor, ?_⟩
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)), link]
  rw [mem]
  exact SerializerWord.read32 (versionBytes_read _ _ _)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
