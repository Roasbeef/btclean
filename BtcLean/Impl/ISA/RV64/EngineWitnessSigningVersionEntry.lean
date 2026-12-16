import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionBuffer

/-!
  # The RV64 indirect transaction writer dispatch

  Checked claims:
  * The live table supplies the linked write target.
  * The four source bytes are exactly the version codec output.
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

/-- The SHA writer's measured entry on the first transaction word. -/
structure VersionCall (v : UInt32) (d t : State) : Prop where
  /-- Every instruction up to and including the linked indirect call ran. -/
  trace : CheckedTrace permissions d t
  /-- The call enters the linked SHA writer. -/
  pc : t.pc = btcdRV64ShaWriteBase
  /-- The link is the instruction following the call. -/
  link : t.regs 1 = btcdRV64TxEncodeBodyBase + 136
  /-- The body stack and goroutine thread are unchanged. -/
  caller : t.regs 2 = bodySP ∧ t.regs 27 = 0x6000
  /-- The indirect call uses the actual method word. -/
  target : t.regs 5 = btcdRV64ShaWriteBase
  /-- The slice covers the transmitted four bytes with the original capacity. -/
  args : t.regs 10 = hashPtr ∧ t.regs 11 = buffer ∧ t.regs 12 = 4 ∧ t.regs 13 = 8
  /-- The previous version transfer and stack spills are the complete memory effect. -/
  mem : t.mem = versionBuffer d.mem v

/-- The body at this caller dispatches through the original method
table with the measured scratch slice and digest receiver. -/
theorem SerializerBody.versionCall (state : SerializerBody baseMem tx i h sig method ptr b d)
    (fresh : ScratchGrant scratch a b) :
    ∃ t, VersionCall tx.body.version d t := by
  obtain ⟨z, fill, site, sp, gor, tag, obj, dst, full, out⟩ := state.fillVersion fresh
  have img := SigningSerial.bodyMethod state.linked
  have same := versionBuffer_frame d.mem tx.body.version
  have code : Text.Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody z.mem := by
    rw [out]
    exact (versionBytes_frame _ _).mapped
      (separate (by decide) (by decide +kernel) (by decide))
      ((versionLocals_frame _).mapped
        (separate (by decide) (by decide +kernel) (by decide)) img.1)
  have target : readLE z.mem (z.regs 11 + 24) 8 = btcdRV64ShaWriteBase := by
    rw [tag, out, same _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), ← state.call.writer.1]
    exact state.words.2.2.2
  obtain ⟨t, call, pc, link, top, g, entry, receiver, ptr, len, cap, same⟩ :=
    serializerVersionCall code img.2.1 (by rw [tag]; exact ⟨by decide, readable (by decide)⟩)
      target
  rw [← site] at call
  exact ⟨t, fill.trans call, pc, link, ⟨top.trans sp, g.trans gor⟩, entry,
    ⟨receiver.trans obj, ptr.trans dst, len, cap.trans full⟩, same.trans out⟩

/-- The four actual source bytes have the independent wire encoding
of the original working transaction's version. -/
theorem VersionCall.argument {v : UInt32} (call : VersionCall v d t) :
    ShaReply.argument t.mem (t.regs 11) (t.regs 12) = Codec.encode v := by
  rw [call.args.2.1, call.args.2.2.1, call.mem, versionBuffer]
  exact SerializerWord.read32 (versionBytes_read _ _ _)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
