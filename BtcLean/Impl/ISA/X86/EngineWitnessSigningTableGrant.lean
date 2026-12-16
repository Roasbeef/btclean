import BtcLean.Impl.ISA.X86.EngineWitnessSigningTableKept

/-!
  # The dynamic writer table returned to the driver

  Checked claims:
  * The runtime response yields a fresh table matching the writer
    and allocated digest type, with the actual linked Write method.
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

/-- The response at the first writer-cache miss. Runtime-internal
state is opaque. The modeled branch leaves the cache unmodified. -/
structure WriterGrant (scratch : Memory) (d e : State) : Prop where
  /-- The guarded runtime response consumes the actual request. -/
  reply : writerReply scratch d = some e
  /-- The driver resumes at the pushed continuation. -/
  pc : e.pc = btcdAMD64DoubleHashRawBase + 140
  /-- AX is the address of the new dynamic method table. -/
  result : e.regs 0 = writerPtr
  /-- The register response follows the Go helper convention. -/
  caller : e.regs 4 = d.regs 4 + 8 ∧ e.regs 5 = d.regs 5 ∧ e.regs 14 = d.regs 14 ∧
    e.fsBase = d.fsBase ∧ e.regs 46 = d.regs 46 ∧ e.regs 47 = d.regs 47
  /-- The two spill slots and lower stack are writable. -/
  writable : UserSpan (hashAccess permissions).writable 0x7000 (shaScratch driverSP + 24)
  /-- The returned table lies beyond all prior allocations in this window. -/
  fresh : Allocated (hashAccess permissions) (bufferKeep driverSP writerPtr) driverSP writerPtr 32
  /-- The response's entire visible memory effect is fixed. -/
  mem : e.mem = writerMemory scratch d
  /-- Both argument spills use the values supplied by the driver. -/
  slots : readLE e.mem driverSP 8 = btcdAMD64DoubleHashRawBase + 140 ∧
    readLE e.mem (driverSP + 8) 8 = d.regs 0 ∧ readLE e.mem (driverSP + 16) 8 = d.regs 3
  /-- The four words hold the interface, concrete pointer, zero
  hash and padding, and the Write method. -/
  fields : readLE e.mem writerPtr 8 = btcdAMD64WriterTypeBase ∧
    readLE e.mem (writerPtr + 8) 8 = btcdAMD64ShaDigestPointerTypeBase ∧
    readLE e.mem (writerPtr + 16) 8 = 0 ∧
    readLE e.mem (writerPtr + 24) 8 = btcdAMD64ShaWriteBase

/-- Every private-stack choice on this service branch returns the
measured dynamic table, preserving the link and both argument words. -/
theorem WriterRequest.grant (req : WriterRequest z d) (scratch : Memory) :
    ∃ e, WriterGrant scratch d e := by
  refine ⟨resume d writerPtr (writerMemory scratch d),
    req.reply scratch, req.link, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    writable (by decide) (by decide), writerSpace.2, rfl, req.slots scratch, ?_⟩
  dsimp only [resume, writerMemory]
  rw [req.args.1, req.args.2, req.methods.writer.target, req.methods.writer.write]
  exact WriterTable.fields ..

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
