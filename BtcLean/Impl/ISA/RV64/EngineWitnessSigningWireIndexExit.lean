import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePort

/-!
  # The RV64 outpoint writer return

  Checked claims:
  * The index response preserves the +80 link and three caller words.
  * The reached input writer observes both nil error words.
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

/-- The reply to the measured four-byte call appends the index.
The checked return then restores the caller with that same stream. -/
theorem PointLive.exit {value : UInt32} (live : PointLive baseMem tx i h sig method ptr n
    prior u.mem)
    (call : WireWordCall wirePointSP (btcdRV64WriteOutPointBufBase + 156) value u)
    (reply : ShaWriteGrant scratch (btcdRV64WriteOutPointBufBase + 156)
      prior (Codec.encode value) u t) :
    ∃ w, CheckedTrace permissions t w ∧
      InputPort baseMem tx i h sig method ptr n (prior ++ Codec.encode value) 80 w := by
  have done := live.written reply call.caller.1 call.args.1
  have img := SigningSerial.pointMethod done.ready.linked
  have sp := reply.caller.1.trans call.caller.1
  obtain ⟨w, trace, loc, top, g, tag, data, mem⟩ :=
    wireIndexReturn (r := t.regs) (btcdRV64WriteTxInBufBase + 80) img.1 img.2.1
      (by rw [sp]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [sp]; simpa using done.point.1) (by decide)
  rw [← reply.pc] at trace
  rw [sp] at top
  exact ⟨w, trace, mem.symm ▸ done.held, mem.symm ▸ done.ready, mem.symm ▸ done.input,
    loc, ⟨top, g.trans (reply.caller.2.trans call.caller.2)⟩,
    ⟨tag.trans reply.result.2.1, data.trans reply.result.2.2⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
