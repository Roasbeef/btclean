import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagEntry
import BtcLean.Impl.ISA.RV64.ExecuteWireTagSize
import BtcLean.Impl.ISA.RV64.ExecuteWireTagAllocate

/-!
  # The preserved RV64 binary writer arguments

  Checked claims:
  * The saved writer, order and value occupy the original three interface pairs.
  * The outer callback link and the four-byte source are in the two gaps.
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

/-- BinaryWrite reserves 208 bytes below the callback's link. -/
def tagSP : Word := encoderSP - 208

/-- These words are needed after the size computation and allocation. -/
def TagSlots (method : UInt8) (m : Memory) : Prop :=
  readLE m (tagSP + 0) 8 = btcdRV64CalcSignatureHashFuncBase + 104 ∧
  readLE m (tagSP + 208) 8 = btcdRV64DoubleHashRawBase + 176 ∧
  readLE m (tagSP + 216) 8 = writerPtr ∧ readLE m (tagSP + 224) 8 = hashPtr ∧
  readLE m (tagSP + 232) 8 = btcdRV64LittleEndianITabBase ∧
  readLE m (tagSP + 240) 8 = btcdRV64ZeroBase ∧
  readLE m (tagSP + 248) 8 = btcdRV64Uint32TypeBase ∧
  readLE m (tagSP + 256) 8 = encoderSP + 60 ∧
  (readLE m (encoderSP + 60) 4).truncate 32 = method.toUInt32.toBitVec

/-- The seven stores preserve the callback's link and signing
method while recording both words of each interface. -/
theorem TagEntry.save (entry : TagEntry baseMem method prior s) :
    TagSlots method (tagSaved s.mem tagSP s.regs) := by
  obtain ⟨typ, ptr, value⟩ := entry.value
  rw [ptr] at value
  have frame := tagSaved_frame (m := s.mem) (sp := tagSP) (r := s.regs)
  have word := frame (encoderSP + 60) 4 (separate (by decide) (by decide) (by decide))
  unfold TagSlots
  rw [word, value]
  simp (disch := decide) only [tagSaved, DisjointRead.read_field, readLE_store64]
  exact ⟨entry.link, entry.outer, entry.writer.1, entry.writer.2,
    entry.order.1, entry.order.2, typ, ptr, trivial⟩

/-- The writer's local bytes below the saved arguments and above
the link are disjoint from every slot needed by its continuation. -/
theorem TagSlots.keep (slots : TagSlots method m) (frame : Framed m heap sp n)
    (lo : (tagSP + 8).toNat ≤ sp.toNat) (hi : sp.toNat + n ≤ encoderSP.toNat) :
    TagSlots method heap := by
  have skip {p : Word} {k : Nat} (bound : p.toNat + k ≤ 2 ^ 64)
      (gap : p.toNat + k ≤ (tagSP + 8).toNat ∨ encoderSP.toNat ≤ p.toNat) :
      readLE heap p k = readLE m p k := by
    exact frame _ _ (separate (hi.trans (by decide)) bound (by omega))
  unfold TagSlots
  simp (disch := decide) only [skip]
  exact slots

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
