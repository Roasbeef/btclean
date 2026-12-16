import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagType

/-!
  # The measured RV64 signing method size

  Checked claims:
  * Both type tests and the checked size return use the retained method pointer.
  * The size is four and there is no incoming byte slice.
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

/-- The value and nil slice returned by the linked size helper. -/
structure TagMeasured (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (t : State) : Prop where
  /-- The original stream survives the helper's two spills. -/
  ready : WireWriter t.mem prior
  /-- The caller still has its original allocation method. -/
  support : WriterSupport baseMem t.mem
  /-- The measured arguments survive the helper. -/
  slots : TagSlots method t.mem
  /-- The size branch is reached at +72. -/
  pc : t.pc = btcdRV64BinaryWriteBase + 72
  /-- The binary writer's frame and goroutine remain active. -/
  caller : t.regs 2 = tagSP ∧ t.regs 27 = 0x6000
  /-- The size helper gives four and an empty existing byte slice. -/
  reply : t.regs 10 = 4 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.regs 13 = 0

/-- The linked helper identifies its actual argument by hash and
descriptor identity. It reports the same size as the installed header. -/
theorem TagSize.measure (call : TagSize baseMem method prior t) :
    ∃ u, CheckedTrace permissions t u ∧ TagMeasured baseMem method prior u ∧
      u.regs 10 = readLE t.mem (t.regs 10) 8 := by
  have code := call.ready.pool.binaryDataSize
  obtain ⟨v, start, pc, link, sp, thread, mem⟩ :=
    wireTagSize code.1 code.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) call.caller.1 call.arg.1
      ⟨by decide, readable (by decide)⟩ (separate (by decide) (by decide) (by decide))
      call.ready.pool.uint32Hash
  rw [← call.pc] at start
  have frame : Framed t.mem v.mem (tagSP + 8) 16 := mem.symm ▸ sizeSaved_frame _ _ _ _
  have ready := call.ready.caller frame (by decide) (by decide)
  have image := ready.pool.binaryDataSize
  obtain ⟨u, ret, addr, top, gor, size, ptr, len, cap, eq⟩ :=
    wireTagResult image.1 image.2.1 (link.trans call.link)
  rw [← pc] at ret
  exact ⟨u, start.trans ret, ⟨eq.symm ▸ ready,
    eq.symm ▸ call.support.stack frame (by decide) (by decide),
    eq.symm ▸ call.slots.keep frame (by decide) (by decide), addr,
    ⟨top.trans sp, gor.trans (thread.trans call.caller.2)⟩, size, ptr, len, cap⟩,
    by rw [size, call.arg.1, call.ready.pool.uint32.1]⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
