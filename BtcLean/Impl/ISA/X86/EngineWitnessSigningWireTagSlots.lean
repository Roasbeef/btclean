import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagCall
import BtcLean.Impl.ISA.X86.ExecuteWireTagAllocate

/-!
  # The x86-64 byte-order and writer arguments

  Checked claims:
  * The caller link lies between the saved BP and the original interface pairs.
  * A lower frame preserves the full method and all saved arguments.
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

/-- The binary writer saves BP above its 200-byte working area. -/
def tagSP : Word := encodeSP - 208

/-- The actual callback, writer and both interface pairs survive in
the binary writer's slots. The method remains at its original address. -/
def TagSlots (method : UInt8) (m : Memory) : Prop :=
  readLE m (tagSP + 200) 8 = encodeSP + 64 ∧
  readLE m (tagSP + 208) 8 = btcdAMD64CalcSignatureHashFuncBase + 118 ∧
  readLE m (tagSP + 216) 8 = writerPtr ∧ readLE m (tagSP + 224) 8 = hashPtr ∧
  readLE m (tagSP + 232) 8 = btcdAMD64LittleEndianITabBase ∧
  readLE m (tagSP + 240) 8 = btcdAMD64ZeroBase ∧
  readLE m (tagSP + 248) 8 = btcdAMD64Uint32TypeBase ∧
  readLE m (tagSP + 256) 8 = encodeSP + 60 ∧
  (readLE m (encodeSP + 60) 4).truncate 32 = method.toUInt32.toBitVec

/-- The seven checked saves preserve both the pushed +118 return
and the entire method copied by the callback. -/
theorem TagEntry.saved (entry : TagEntry origin method prior s) :
    TagSlots method (tagSaved s.mem tagSP s.regs) := by
  have link : readLE s.mem (tagSP + 208) 8 = btcdAMD64CalcSignatureHashFuncBase + 118 :=
    entry.link
  have value := entry.value.2.2
  rw [entry.value.2.1] at value
  have keep := tagSaved_frame s.mem tagSP s.regs (encodeSP + 60) 4
    (separate (by decide) (by decide) (by decide))
  unfold TagSlots
  rw [keep]
  unfold tagSaved
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight,
    entry.caller.2.1, entry.writer.1, entry.writer.2, entry.order.1, entry.order.2,
    entry.value.1, entry.value.2.1, link, value, and_self]

/-- Earlier arguments survive all local writes below the saved BP. -/
theorem TagSlots.keep (slots : TagSlots method m)
    (frame : Framed m heap sp n) (hi : sp.toNat + n ≤ (tagSP + 200).toNat) :
    TagSlots method heap := by
  have keep {a : Word} {k : Nat} (lo : (tagSP + 200).toNat ≤ a.toNat)
      (bound : a.toNat + k ≤ hashPtr.toNat) :
      readLE heap a k = readLE m a k :=
    frame _ _ (separate (hi.trans (by decide)) (bound.trans hashPtr.isLt.le) (.inl (hi.trans lo)))
  unfold TagSlots
  simp (disch := decide) only [keep]
  exact slots

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
