import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagRestored

/-!
  # The final RV64 signing message write

  Checked claims:
  * The saved interface and measured four-byte argument reach the actual SHA writer.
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

/-- The checked method write retains the earlier body stream and
the four-byte allocation made for the final signing method. -/
structure TagWriter (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (t : State) : Prop where
  /-- Earlier caller frames and the measured writer remain in place. -/
  held : TagHeld baseMem method prior t.mem
  /-- The entered method is the SHA writer. -/
  pc : t.pc = btcdRV64ShaWriteBase
  /-- The checked call names its original binary writer continuation. -/
  link : t.regs 1 = btcdRV64BinaryWriteBase + 134
  /-- The original caller and goroutine remain available. -/
  caller : t.regs 2 = tagSP ∧ t.regs 27 = 0x6000
  /-- The two interface words select the already active digest. -/
  receiver : t.regs 10 = hashPtr
  /-- The actual argument uses the entire allocated slice. -/
  slice : t.regs 11 = tagPtr ∧ t.regs 12 = 4 ∧ t.regs 13 = 4
  /-- The measured argument agrees with the method codec. -/
  payload : ShaReply.argument t.mem (t.regs 11) (t.regs 12) = Codec.encode method.toUInt32

/-- The binary writer dispatches the measured four-byte argument
using the actual writer slot after both byte-order returns. -/
theorem TagMethod.emit (call : TagMethod baseMem method prior k) :
    ∃ t, CheckedTrace permissions k t ∧ TagWriter baseMem method prior t := by
  obtain ⟨s, path, held, pc, sp, gor, bytes⟩ := call.returned
  have code := held.ready.pool.binaryWrite
  obtain ⟨_, _, tab, receiver, _⟩ := held.slots
  obtain ⟨t, send, addr, link, top, g, obj, ptr, len, cap, mem⟩ :=
    wireTagSend (entry := btcdRV64ShaWriteBase) code.1 code.2.1 sp
      ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      ⟨by decide, readable (by decide)⟩
      (by rw [tab]; exact ⟨by decide, readable (by decide)⟩)
      ⟨by decide, readable (by decide)⟩ (by rw [tab]; exact held.ready.table)
  rw [← pc] at send
  refine ⟨t, path.trans send, mem.symm ▸ held, addr, link, ⟨top, g.trans gor⟩,
    obj.trans receiver, ⟨ptr.trans held.ptr, len.trans held.count, cap.trans held.count⟩, ?_⟩
  rw [mem, ptr, held.ptr, len, held.count, bytes]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
