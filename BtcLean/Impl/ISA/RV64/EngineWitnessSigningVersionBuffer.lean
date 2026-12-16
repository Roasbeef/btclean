import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionFill

/-!
  # The selected RV64 transaction version in the scratch buffer

  Checked claims:
  * Both the header read and the four stores use the measured buffer.
  * Only the new frame and the four transmitted bytes can change.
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

/-- The first write follows the prologue's saves without any runtime call. -/
def versionBuffer (m : Memory) (v : UInt32) : Memory :=
  versionBytes (versionLocals m) buffer v.toBitVec

/-- The version prologue changes only part of the body frame and scratch slice. -/
def VersionFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead bodySP 176 a n → DisjointRead buffer 4 a n →
    readLE heap a n = readLE m a n

/-- The executed stores preserve every read disjoint from the two ranges. -/
theorem versionBuffer_frame (m : Memory) (v : UInt32) :
    VersionFrame m (versionBuffer m v) := by
  intro a n stack area
  rw [versionBuffer, versionBytes_frame _ _ _ _ area]
  exact versionLocals_frame _ _ _ stack

/-- The original transaction supplies the version. The reached
eight-byte grant authorizes the copy into its first four bytes. -/
theorem SerializerBody.fillVersion (state : SerializerBody baseMem tx i h sig method ptr b d)
    (fresh : ScratchGrant scratch a b) :
    ∃ z, CheckedTrace permissions d z ∧ z.pc = btcdRV64TxEncodeBodyBase + 120 ∧
      z.regs 2 = bodySP ∧ z.regs 27 = 0x6000 ∧ z.regs 11 = writerPtr ∧
      z.regs 12 = hashPtr ∧ z.regs 15 = buffer ∧ z.regs 17 = 8 ∧
      z.mem = versionBuffer d.mem tx.body.version := by
  obtain ⟨v, step, pc, top, g, hdr, table, receiver, src, cap, mem⟩ := state.saveVersion
  have img := SigningSerial.bodyMethod state.linked
  have code := (versionLocals_frame _).mapped
    (separate (by decide) (by decide +kernel) (by decide)) img.1
  rw [← mem] at code
  have save : Span permissions.writable buffer 4 := by
    have span := fresh.fresh.2.1
    exact ⟨by decide, fun j hj => span.2 j (by omega)⟩
  have word : (readLE v.mem (v.regs 10) 4).truncate 32 = tx.body.version.toBitVec := by
    rw [hdr, mem, versionLocals_frame _ _ _ (separate (by decide) (by decide) (by decide))]
    exact state.data.fields.version
  obtain ⟨z, fill, site, sp, gor, tag, obj, dst, full, out⟩ :=
    serializerVersionBytes code img.2.1
      (by rw [src]; exact separate (by decide) (by decide +kernel) (by decide))
      (src.symm ▸ save) (by rw [src]; exact fresh.fresh.2.2.1)
      (by rw [hdr]; exact ⟨by decide, readable (by decide)⟩) word
  rw [← pc] at fill
  rw [src, mem] at out
  exact ⟨z, step.trans fill, site, sp.trans top, gor.trans g, tag.trans table,
    obj.trans receiver, dst.trans src, full.trans cap, out⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
