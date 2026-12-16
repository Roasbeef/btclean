import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReceiveReply
import BtcLean.Impl.ISA.RV64.ExecuteSerializerAllocate

/-!
  # The typed RV64 serializer buffer request

  Checked claims:
  * The zero channel byte takes the measured allocation branch.
  * The actual allocator reads a one-byte descriptor and both lengths eight.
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

/-- The receive continuation enters the installed allocator with
all three slice arguments and the actual encoder link. -/
structure ScratchCall (e a : State) : Prop where
  /-- No instructions in the fallback branch were skipped. -/
  trace : CheckedTrace permissions e a
  /-- The actual transition reaches the linked allocation method. -/
  pc : a.pc = btcdRV64MakeSliceBase
  /-- The encoder resumes at offset 124. -/
  link : a.regs 1 = btcdRV64TxEncodeBase + 124
  /-- The caller's registers still identify this encoder. -/
  caller : a.regs 2 = serializerSP ∧ a.regs 27 = 0x6000
  /-- The allocator argument points to the byte type. -/
  ptr : a.regs 10 = btcdRV64ByteTypeBase
  /-- The length and capacity are both eight. -/
  size : a.regs 11 = 8 ∧ a.regs 12 = 8
  /-- No store occurs before the allocator call. -/
  mem : a.mem = e.mem
  /-- The element size in the reached memory is one. -/
  stride : readLE a.mem (a.regs 10) 8 = 1
  /-- The allocator itself is mapped with execute access. -/
  code : Loaded live old a.mem btcdRV64MakeSliceBase btcdRV64MakeSlice
    (TextAccess permissions btcdRV64MakeSliceBase btcdRV64MakeSlice.size)
  /-- The actual element type is readable in the reached memory. -/
  elem : Loaded live old a.mem btcdRV64ByteTypeBase btcdRV64ByteType
    (Span permissions.readable btcdRV64ByteTypeBase btcdRV64ByteType.size)
  /-- The guard is unchanged. -/
  guard : readLE a.mem (0x6000 + 16) 8 = 0x7000

/-- The runtime response supplies the actual zero flag and the saved
+92 link. The linked encoder follows that branch into makeslice. -/
theorem Received.request (answer : Received scratch k e) (ask : ReceiveAt method g k) :
    ∃ a, ScratchCall e a := by
  have code := SigningSerial.encode (SigningSerial.after ask.linked answer.kept)
  have support := ask.support.after answer.kept
  have elem := (ask.runtime.after answer.kept).byte
  have start : e.pc = btcdRV64TxEncodeBase + 92 := by
    rw [answer.failed]
    exact ask.call.link
  have zero : e.regs 10 = 0 := by rw [answer.failed]; rfl
  obtain ⟨a, run, pc, link, stack, thread, ptr, len, cap, mem, stride⟩ :=
    serializerAllocate code.1 code.2.1 support elem zero
  rw [← start] at run
  have caller : e.regs 2 = serializerSP ∧ e.regs 27 = 0x6000 := by
    rw [answer.failed]
    exact ask.call.caller
  exact ⟨a, run, pc, link, ⟨stack.trans caller.1, thread.trans caller.2⟩,
    ptr, ⟨len, cap⟩, mem, stride, mem.symm ▸ support.allocator, mem.symm ▸ elem,
    by rw [mem, answer.frame _ _ (separate (by decide) (by decide) (by decide)), ask.guard]⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
