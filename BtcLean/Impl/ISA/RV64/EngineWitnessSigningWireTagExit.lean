import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagTransmit

/-!
  # The RV64 binary writer and callback exits

  Checked claims:
  * The two checked returns restore the hashing driver with the complete signing stream.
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

/-- The original hashing driver now has the entire selected message,
its saved digest receiver and its actual return links. -/
structure MessageReady (baseMem : Memory) (bytes : List UInt8) (v : State) : Prop where
  /-- The digest contains the body followed by its method bytes. -/
  ready : WireWriter v.mem bytes
  /-- The driver, signer and destination remain live. -/
  support : WriterSupport baseMem v.mem
  /-- The return is to the original driver's continuation. -/
  pc : v.pc = btcdRV64DoubleHashRawBase + 176
  /-- Both checked returns have restored the driver frame and thread. -/
  caller : v.regs 2 = driverSP ∧ v.regs 27 = 0x6000
  /-- The writer and callback both returned nil. -/
  result : v.regs 10 = 0 ∧ v.regs 11 = 0

/-- The writer passes the two error words to the callback. The
actual nil result selects the successful return to the driver. -/
theorem TagWriter.finish (writer : TagWriter baseMem method prior t)
    (reply : ShaWriteGrant scratch (btcdRV64BinaryWriteBase + 134) prior
      (Codec.encode method.toUInt32) t u) :
    ∃ v, CheckedTrace permissions u v ∧
      MessageReady baseMem (prior ++ Codec.encode method.toUInt32) v := by
  obtain ⟨ready, support, link, outer⟩ := writer.kept reply
  have top := reply.caller.1.trans writer.caller.1
  have img := ready.pool.binaryWrite
  obtain ⟨s, path, pc, sp, gor, nil, _, mem⟩ :=
    wireTagDone (r := u.regs) img.1 img.2.1
      (by rw [top]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [top, link])
  rw [← reply.pc] at path
  have stack : s.regs 2 = encoderSP := by rw [sp, top]; rfl
  have live : WireWriter s.mem (prior ++ Codec.encode method.toUInt32) := mem.symm ▸ ready
  have code := SigningSerial.callback live.linked
  obtain ⟨v, back, addr, stack', g, ok, err, same⟩ :=
    wireTagReturn (r := s.regs) (btcdRV64DoubleHashRawBase + 176) code.1 code.2.1
      (by rw [stack]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [stack, mem, outer]) (by decide) (nil.trans reply.result.2.1)
  rw [← pc] at back
  rw [stack] at stack'
  exact ⟨v, path.trans back, same.symm ▸ live, (same.trans mem).symm ▸ support, addr,
    ⟨stack', g.trans (gor.trans (reply.caller.2.trans writer.caller.2))⟩, ok, err⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
