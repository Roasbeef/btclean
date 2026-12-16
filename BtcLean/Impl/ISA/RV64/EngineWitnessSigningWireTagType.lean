import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagSlots
import BtcLean.Impl.ISA.RV64.ExecuteWireTagResult

/-!
  # The reached UInt32 descriptor and size entry

  Checked claims:
  * The installed type names the linked hash discriminator and a four-byte scalar.
  * The measured stack admits both link saves and the original three interface pairs.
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

/-- The installed Go UInt32 header supplies its hash word at byte 16. -/
theorem PoolImages.uint32Hash (images : PoolImages m) :
    readLE m (btcdRV64Uint32TypeBase + 16) 4 = 0x16d806e3 := by
  have table := images.symbol (base := btcdRV64Uint32TypeBase)
    (bytes := btcdRV64Uint32Type) 9 rfl
  exact (Text.readText (by decide +kernel) table.1 16 4 (by decide +kernel)).trans
    (by decide +kernel)

/-- The same linked UInt32 descriptor has size four, pointer prefix zero
and scalar type kind ten. -/
theorem PoolImages.uint32 (images : PoolImages m) :
    readLE m btcdRV64Uint32TypeBase 8 = 4 ∧
    readLE m (btcdRV64Uint32TypeBase + 8) 8 = 0 ∧
    readLE m (btcdRV64Uint32TypeBase + 23) 1 = 10 := by
  have table := images.symbol (base := btcdRV64Uint32TypeBase)
    (bytes := btcdRV64Uint32Type) 9 rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (Text.readText (by decide +kernel) table.1 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  · exact (Text.readText (by decide +kernel) table.1 8 8 (by decide +kernel)).trans
      (by decide +kernel)
  exact (Text.readText (by decide +kernel) table.1 23 1 (by decide +kernel)).trans
    (by decide +kernel)

/-- The actual call to intDataSize receives the UInt32 method value. -/
structure TagSize (baseMem : Memory) (method : UInt8) (prior : List UInt8) (t : State) : Prop where
  /-- The original digest and images remain installed. -/
  ready : WireWriter t.mem prior
  /-- The outer caller and runtime type are available. -/
  support : WriterSupport baseMem t.mem
  /-- The saved arguments and two links are intact. -/
  slots : TagSlots method t.mem
  /-- The size query is about to begin. -/
  pc : t.pc = btcdRV64BinaryDataSizeBase
  /-- The top frame and goroutine match the no-growth path. -/
  caller : t.regs 2 = tagSP ∧ t.regs 27 = 0x6000
  /-- The size query returns at the actual branch. -/
  link : t.regs 1 = btcdRV64BinaryWriteBase + 72
  /-- The two words are the type and data of the measured method. -/
  arg : t.regs 10 = btcdRV64Uint32TypeBase ∧ t.regs 11 = encoderSP + 60

/-- The original link and stack guard select the binary writer's
normal prologue and the measured size call. -/
theorem TagEntry.query (entry : TagEntry baseMem method prior s) :
    ∃ t, CheckedTrace permissions s t ∧ TagSize baseMem method prior t := by
  have code := entry.ready.pool.binaryWrite
  obtain ⟨top, gor⟩ := entry.caller
  obtain ⟨t, run, pc, link, sp, thread, typ, ptr, mem⟩ :=
    wireTagSave (sp := tagSP) code.1 code.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [gor]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [gor, top, entry.ready.guard]; decide)
  rw [← entry.pc] at run
  have frame : Framed s.mem t.mem tagSP 264 := mem.symm ▸ tagSaved_frame
  exact ⟨t, run, entry.ready.caller frame (by decide) (by decide),
    entry.support.stack frame (by decide) (by decide), mem.symm ▸ entry.save, pc,
    ⟨sp, thread.trans gor⟩, link, typ.trans entry.value.1, ptr.trans entry.value.2.1⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
