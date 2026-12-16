import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagWritten

/-!
  # The two checked RV64 byte-order returns

  Checked claims:
  * The actual method and fast encoder links restore the binary writer with all four bytes.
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

/-- The method and fast encoder consume the two links saved by the
nested prologues and preserve the measured slice through both returns. -/
theorem TagMethod.returned (call : TagMethod baseMem method prior k) :
    ∃ t, CheckedTrace permissions k t ∧ TagHeld baseMem method prior t.mem ∧
      t.pc = btcdRV64BinaryWriteBase + 116 ∧ t.regs 2 = tagSP ∧ t.regs 27 = 0x6000 ∧
      ShaReply.argument t.mem tagPtr 4 = Codec.encode method.toUInt32 := by
  obtain ⟨s, stores, live, link, pc, sp, gor, bytes⟩ := call.write
  have code := live.held.ready.pool.putUint32
  obtain ⟨u, back, addr, top, thread, mem⟩ :=
    wireTagBack (r := s.regs) code.1 code.2.1
      (by rw [sp]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [sp]; exact link)
  rw [← pc] at back
  have now : FastLive baseMem method prior u.mem := mem.symm ▸ live
  have caller : u.regs 2 = fastSP := by rw [top, sp]; rfl
  have image := now.held.ready.pool.binaryFast
  obtain ⟨t, restore, loc, stack, g, out⟩ :=
    wireTagRestore (r := u.regs) image.1 image.2.1
      (by rw [caller]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [caller]; exact now.link)
  rw [← addr] at restore
  refine ⟨t, stores.trans (back.trans restore), out.symm ▸ now.held, loc, ?_,
    g.trans (thread.trans gor), ?_⟩
  · rw [stack, caller]; rfl
  rw [out, mem, bytes]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
