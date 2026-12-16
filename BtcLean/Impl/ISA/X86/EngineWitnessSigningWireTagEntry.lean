import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireReleaseReturn
import BtcLean.Impl.ISA.X86.ExecuteWireTagReturn

/-!
  # The x86-64 binary signing-method call

  Checked claims:
  * The reached callback supplies the original writer and both pairs of interface arguments.
  * The actual method bytes and the byte-order table entry are measured at the call.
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

/-- The callback and driver words remain above any lower frame or
the four-byte method copy. -/
theorem CallbackSlots.keep (slots : CallbackSlots m) (frame : Framed m heap sp n)
    (hi : sp.toNat + n ≤ (encodeSP + 64).toNat) : CallbackSlots heap := by
  have keep {a : Word} {k : Nat} (lo : (encodeSP + 64).toNat ≤ a.toNat)
      (bound : a.toNat + k ≤ hashPtr.toNat) :
      readLE heap a k = readLE m a k :=
    frame _ _ (separate (hi.trans (by decide)) (bound.trans hashPtr.isLt.le) (.inl (hi.trans lo)))
  unfold CallbackSlots
  simp (disch := decide) only [keep]
  exact slots

/-- The actual binary writer receives the uint32 method, little-endian
byte order and the same live SHA writer that encoded the transaction. -/
structure TagEntry (origin : Memory) (method : UInt8) (prior : List UInt8) (s : State) : Prop where
  /-- The hash still contains the encoded body and all service code remains mapped. -/
  data : ReleaseData origin s.mem prior
  /-- Both earlier links, writer words and destination survive the call. -/
  upper : CallbackSlots s.mem
  /-- The linked call reaches encoding/binary.Write. -/
  pc : s.pc = btcdAMD64BinaryWriteBase
  /-- The measured return address points to the callback's error check. -/
  link : readLE s.mem encodeSP 8 = btcdAMD64CalcSignatureHashFuncBase + 118
  /-- The incoming callback frame and thread are intact. -/
  caller : s.regs 4 = encodeSP ∧ s.regs 5 = encodeSP + 64 ∧
    s.regs 14 = 0x6000 ∧ s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- AX and BX have the actual writer pair. -/
  writer : s.regs 0 = writerPtr ∧ s.regs 3 = hashPtr
  /-- CX and DI supply the little-endian interface. -/
  order : s.regs 1 = btcdAMD64LittleEndianITabBase ∧ s.regs 7 = btcdAMD64ZeroBase
  /-- SI selects uint32 and R8 points to the method copied by the callback. -/
  value : s.regs 6 = btcdAMD64Uint32TypeBase ∧ s.regs 8 = encodeSP + 60 ∧
    (readLE s.mem (s.regs 8) 4).truncate 32 = method.toUInt32.toBitVec

/-- The measured argument points to the four encoded method bytes. -/
theorem TagEntry.argument (entry : TagEntry origin method prior s) :
    ShaReply.argument s.mem (s.regs 8) 4 = Codec.encode method.toUInt32 :=
  SerializerWord.read32 entry.value.2.2

/-- The linked byte-order table dispatches the uint32 operation
through the original PutUint32 entry. -/
theorem TagEntry.slot (entry : TagEntry origin method prior s) :
    readLE s.mem (s.regs 1 + 32) 8 = btcdAMD64PutUint32Base := by
  rw [entry.order.1]
  exact entry.data.pool.putUint32Slot

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
