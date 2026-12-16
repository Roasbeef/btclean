import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagRoom

/-!
  # The x86-64 SHA state after the signing method

  Checked claims:
  * Every admitted reply extends the earlier SHA stream with exactly the encoded method.
  * The writer and callback retain their real links and caller fields.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word} {origin : Memory}

/-- After submitting the method, the measured writer can return
with both error words zero and the complete preimage in the receiver. -/
structure TagWritten (origin : Memory) (message : List UInt8) (u : State) : Prop where
  /-- The receiver and loaded methods survive the update. -/
  data : ReleaseData origin u.mem message
  /-- The two outer links and the result slot remain available. -/
  upper : CallbackSlots u.mem
  /-- The caller BP and link are above the SHA spill area. -/
  saved : readLE u.mem (tagSP + 200) 8 = encodeSP + 64 ∧
    readLE u.mem (tagSP + 208) 8 = btcdAMD64CalcSignatureHashFuncBase + 118
  /-- The actual link resumes the writer. -/
  pc : u.pc = btcdAMD64BinaryWriteBase + 215
  /-- The caller regains its stack and thread. -/
  caller : u.regs 4 = tagSP ∧ u.regs 14 = 0x6000 ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- Both error words are nil. -/
  nil : u.regs 3 = 0 ∧ u.regs 1 = 0

/-- The SHA response consumes the actual granted tag bytes.
All three outer callers lie beyond its permitted spills. -/
theorem TagWriter.transmit (call : TagWriter origin p method prior t)
    (reply : ShaWriteGrant scratch (btcdAMD64BinaryWriteBase + 215)
      prior (Codec.encode method.toUInt32) t u) :
    TagWritten origin (prior ++ Codec.encode method.toUInt32) u ∧ u.fsBase = t.fsBase := by
  obtain ⟨top, _, thread, low, high⟩ := call.caller
  obtain ⟨sp, _, g, fs, lo, hi⟩ := reply.caller
  have frame := wireKept (reply.effect top call.args.1) (by decide) (by decide)
    (by decide : (tagSP - 8).toNat + 40 ≤ (tagSP + 200).toNat)
  have keep := frame.driver.kept (by decide)
  rw [top, BitVec.sub_add_cancel] at sp
  refine ⟨⟨⟨call.held.data.ready.append reply top call.args.1 (by decide) (by decide),
    call.held.data.pool.after keep, call.held.data.code.after keep,
    call.held.data.extendHistory frame.driver⟩, ?_,
    ⟨(frame.upper le_rfl (by decide)).trans call.held.slots.1,
      (frame.upper (by decide) (by decide)).trans call.held.slots.2.1⟩, reply.pc,
    ⟨sp, g.trans thread, lo.trans low, hi.trans high⟩, reply.result.2⟩, fs⟩
  unfold CallbackSlots
  simp (disch := decide) only [frame.upper]
  exact call.held.upper

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
