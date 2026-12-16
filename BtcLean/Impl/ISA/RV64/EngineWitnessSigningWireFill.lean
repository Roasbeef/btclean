import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireWord

/-!
  # Filling the RV64 serializer word at either linked site

  Checked claims:
  * The reached four-byte transfer supplies the same versionBytes effect.
  * The filled buffer retains its pointer and capacity.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The index or sequence writer is about to store the four measured byte lanes. -/
def WireLanes (sp site : Word) (value : UInt32) (a : State) : Prop :=
  a.pc = site ∧ a.regs 2 = sp ∧ a.regs 27 = 0x6000 ∧ a.regs 5 = 8 ∧
  a.regs 11 = buffer ∧ WireParts a.regs value.toBitVec

/-- The linked store instructions at this site write the measured word
and preserve both live arguments to the following interface call. -/
theorem WireLanes.fill {site : Word} {value : UInt32}
    (ready : WireWriter a.mem prior)
    (lanes : WireLanes sp site value a)
    (region : Text.Mapped site wireWordCode a.mem ∧
      TextAccess permissions site wireWordCode.size ∧
      DisjointRead buffer 4 site wireWordCode.size) :
    ∃ b, CheckedTrace permissions a b ∧ b.pc = site + 16 ∧
      b.regs 2 = sp ∧ b.regs 27 = 0x6000 ∧ b.regs 5 = 8 ∧ b.regs 11 = buffer ∧
      b.mem = versionBytes a.mem buffer value.toBitVec := by
  obtain ⟨pc, top, thread, cap, addr, parts⟩ := lanes
  obtain ⟨b, trace, next, regs, mem⟩ :=
    wireStore region.1 region.2.1 region.2.2 (by simpa using ready.fresh.2.1.field 0 4 (by decide))
      (by decide) addr parts
  rw [show site + 0 = site from BitVec.add_zero site, ← pc] at trace
  exact ⟨b, trace, next, regs.symm ▸ top, regs.symm ▸ thread, regs.symm ▸ cap,
    regs.symm ▸ addr, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
