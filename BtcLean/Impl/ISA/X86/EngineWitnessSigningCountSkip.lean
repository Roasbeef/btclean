import BtcLean.Impl.ISA.X86.EngineWitnessSigningCountValue

/-!
  # The body skips the witness encoding

  Checked claims:
  * The post-write caller records a zero local marker and
    resumes at the input count setup.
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


/-- The body saves a single no-witness bit in its local area. -/
def noWitness (m : Memory) : Memory := storeLE 1 m (bodySP + 79) 0

/-- The zero marker leaves every read outside that byte unchanged. -/
theorem noWitness_frame (m : Memory) : Framed m (noWitness m) (bodySP + 79) 1 :=
  fun _ _ gap => gap.read_store _ _

/-- The saved arguments remain accessible after the marker store. -/
theorem BodySlots.noWitness (slots : BodySlots m) : BodySlots (noWitness m) := by
  unfold BodySlots
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [KeyHash.noWitness, DisjointRead.read_store]
  exact slots

/-- The checked nil test and base-encoding comparison bypass the
optional marker write. The body resumes at the input-count setup. -/
theorem VersionWritten.skip (written : VersionWritten method tx.body.version q t) :
    ∃ u, CheckedTrace permissions t u ∧ u.pc = btcdAMD64TxEncodeBodyBase + 261 ∧
      u.regs 4 = bodySP ∧ u.regs 5 = bodySP + 112 ∧ u.regs 14 = 0x6000 ∧
      u.fsBase = q.fsBase ∧ u.regs 46 = 0 ∧ u.regs 47 = 0 ∧ u.mem = noWitness t.mem := by
  have img := SigningSerial.bodyEncoder written.linked
  obtain ⟨sp, bp, thread, fs, lo, hi⟩ := written.caller
  obtain ⟨_, _, _, _, _, _, _, mode, _⟩ := written.saved
  obtain ⟨_, s, first, pc, stack, base, gor, seg, low, high, zero, same⟩ :=
    serializerBase (f := t.flags) (fs := t.fsBase) img.1 img.2.1 (readable (by decide))
      sp written.result.2.1 mode
  rw [← written.pc] at first
  have code := img.1
  rw [← same] at code
  obtain ⟨_, u, last, site, regs, tls, mem⟩ :=
    serializerMarker (f := s.flags) (fs := s.fsBase) code img.2.1
      (writable (by decide) (by decide)) stack zero
  rw [← pc] at last
  rw [same] at mem
  refine ⟨u, first.trans last, site, ?_⟩
  rw [regs]
  exact ⟨stack, base.trans bp, gor.trans thread, tls.trans (seg.trans fs),
    low.trans lo, high.trans hi, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
