import BtcLean.Impl.ISA.X86.EngineWitnessSigningPoolImages
import BtcLean.Impl.ISA.X86.EngineWitnessSigningEncoder
import Batteries.Tactic.OpenPrivate

/-!
  # The x86-64 buffer pool at the reached encoder entry

  Checked claims:
  * All six routines retain their original execution permissions.
  * The uint32 hash and both selected switch targets come from mapped bytes.
  * The selected caller supplies the handle after all earlier edits.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment high)

variable {hash sig h : List UInt8} {signature key : Script.Token}

open private extend from BtcLean.Impl.ISA.X86.EngineWitnessSigningHashMethods

/-- The linked SelectSend routine is executable at its loaded address. -/
theorem PoolImages.selectSend (images : PoolImages m) :
    Loaded live old m btcdAMD64SelectSendBase btcdAMD64SelectSend
      (UserSpan (hashAccess permissions).executable btcdAMD64SelectSendBase
        btcdAMD64SelectSend.size) := by
  have lo : 0x400000 ≤ btcdAMD64SelectSendBase.toNat := by decide
  have hi : btcdAMD64SelectSendBase.toNat + btcdAMD64SelectSend.size ≤ 0x800000 := by
    decide +kernel
  exact extend (images.symbol 0 rfl) fun _ a b => .inl ⟨lo.trans a, b.trans_le hi⟩

/-- The linked SelectRecv routine is executable at its loaded address. -/
theorem PoolImages.selectRecv (images : PoolImages m) :
    Loaded live old m btcdAMD64SelectRecvBase btcdAMD64SelectRecv
      (UserSpan (hashAccess permissions).executable btcdAMD64SelectRecvBase
        btcdAMD64SelectRecv.size) := by
  have lo : 0x400000 ≤ btcdAMD64SelectRecvBase.toNat := by decide
  have hi : btcdAMD64SelectRecvBase.toNat + btcdAMD64SelectRecv.size ≤ 0x800000 := by
    decide +kernel
  exact extend (images.symbol 1 rfl) fun _ a b => .inl ⟨lo.trans a, b.trans_le hi⟩

/-- The linked BinaryWrite routine is executable at its loaded address. -/
theorem PoolImages.binaryWrite (images : PoolImages m) :
    Loaded live old m btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite
      (UserSpan (hashAccess permissions).executable btcdAMD64BinaryWriteBase
        btcdAMD64BinaryWrite.size) := by
  have lo : 0x400000 ≤ btcdAMD64BinaryWriteBase.toNat := by decide
  have hi : btcdAMD64BinaryWriteBase.toNat + btcdAMD64BinaryWrite.size ≤ 0x800000 := by
    decide +kernel
  exact extend (images.symbol 2 rfl) fun _ a b => .inl ⟨lo.trans a, b.trans_le hi⟩

/-- The linked value size helper is executable in the caller. -/
theorem PoolImages.binaryDataSize (images : PoolImages m) :
    Loaded live old m btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize
      (UserSpan (hashAccess permissions).executable btcdAMD64BinaryDataSizeBase
        btcdAMD64BinaryDataSize.size) := by
  have lo : 0x400000 ≤ btcdAMD64BinaryDataSizeBase.toNat := by decide
  have hi : btcdAMD64BinaryDataSizeBase.toNat + btcdAMD64BinaryDataSize.size ≤ 0x800000 := by
    decide +kernel
  exact extend (images.symbol 4 rfl) fun _ a b => .inl ⟨lo.trans a, b.trans_le hi⟩

/-- The caller can execute the linked fast value encoder. -/
theorem PoolImages.binaryFast (images : PoolImages m) :
    Loaded live old m btcdAMD64BinaryFastBase btcdAMD64BinaryFast
      (UserSpan (hashAccess permissions).executable btcdAMD64BinaryFastBase
        btcdAMD64BinaryFast.size) := by
  have lo : 0x400000 ≤ btcdAMD64BinaryFastBase.toNat := by decide
  have hi : btcdAMD64BinaryFastBase.toNat + btcdAMD64BinaryFast.size ≤ 0x800000 := by
    decide +kernel
  exact extend (images.symbol 3 rfl) fun _ a b => .inl ⟨lo.trans a, b.trans_le hi⟩

/-- The linked little-endian uint32 method is executable. -/
theorem PoolImages.putUint32 (images : PoolImages m) :
    Loaded live old m btcdAMD64PutUint32Base btcdAMD64PutUint32
      (UserSpan (hashAccess permissions).executable btcdAMD64PutUint32Base
        btcdAMD64PutUint32.size) := by
  have lo : 0x400000 ≤ btcdAMD64PutUint32Base.toNat := by decide
  have hi : btcdAMD64PutUint32Base.toNat + btcdAMD64PutUint32.size ≤ 0x800000 := by
    decide +kernel
  exact extend (images.symbol 5 rfl) fun _ a b => .inl ⟨lo.trans a, b.trans_le hi⟩

/-- The loaded little-endian method table selects the linked
uint32 encoder through the slot at byte offset 32. -/
theorem PoolImages.putUint32Slot (images : PoolImages m) :
    readLE m (btcdAMD64LittleEndianITabBase + 32) 8 = btcdAMD64PutUint32Base := by
  have table := (images.symbol (base := btcdAMD64LittleEndianITabBase)
    (data := btcdAMD64LittleEndianITab) 7 rfl).1
  simp only [readLE]
  erw [table 32 (by decide), table 33 (by decide), table 34 (by decide),
    table 35 (by decide), table 36 (by decide), table 37 (by decide),
    table 38 (by decide), table 39 (by decide)]
  decide +kernel

/-- The uint32 descriptor supplies the hash for both switch indices. -/
theorem PoolImages.uint32Hash (images : PoolImages m) :
    readLE m (btcdAMD64Uint32TypeBase + 16) 4 = 0x16d806e3 := by
  have mapped := (images.symbol (base := btcdAMD64Uint32TypeBase)
    (data := btcdAMD64Uint32Type) 6 rfl).1
  simp only [readLE]
  erw [mapped 16 (by decide), mapped 17 (by decide), mapped 18 (by decide),
    mapped 19 (by decide)]
  decide +kernel

/-- Entry 91 of the fast encoder switch selects its uint32 case. -/
theorem PoolImages.fastUint32Slot (images : PoolImages m) :
    readLE m btcdAMD64BinaryFastUint32Base 8 = btcdAMD64BinaryFastBase + 1145 := by
  have mapped := (images.symbol (base := btcdAMD64BinaryFastUint32Base)
    (data := btcdAMD64BinaryFastUint32) 8 rfl).1
  simp only [readLE]
  erw [mapped 0 (by decide), mapped 1 (by decide), mapped 2 (by decide),
    mapped 3 (by decide), mapped 4 (by decide), mapped 5 (by decide),
    mapped 6 (by decide), mapped 7 (by decide)]
  decide +kernel

/-- Entry 91 of the size switch selects its uint32 case. -/
theorem PoolImages.sizeUint32Slot (images : PoolImages m) :
    readLE m btcdAMD64BinarySizeUint32Base 8 = btcdAMD64BinaryDataSizeBase + 588 := by
  have mapped := (images.symbol (base := btcdAMD64BinarySizeUint32Base)
    (data := btcdAMD64BinarySizeUint32) 9 rfl).1
  simp only [readLE]
  erw [mapped 0 (by decide), mapped 1 (by decide), mapped 2 (by decide),
    mapped 3 (by decide), mapped 4 (by decide), mapped 5 (by decide),
    mapped 6 (by decide), mapped 7 (by decide)]
  decide +kernel

variable {tx : Tx} {w : State} {input : TxIn}

/-- The verifier mapping supplies all channel images at the encoder call. -/
theorem SigningEncoder.imagesOfLayout {source : Memory}
    (enc : SigningEncoder tx i hash signature.data method x c y)
    (writer : SigningWriter tx i hash signature.data method w g x)
    (site : LegacyHashAt source
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (layout : SigningLayout source tx.body i input input.scriptSig.code.val hash) :
    PoolImages y.mem := by
  have images := PoolImages.initial (poolPlacedIn layout.verifier)
  have keep := (site.kept.trans (entry.call.kept exit cut)).trans
    ((start.kept copy.kept).trans (ready.frame.kept.trans
      (writer.held.kept.trans (enc.frame.kept (by decide)))))
  exact images.after keep

/-- The actual transaction edits and driver leave the original channel
and all ten images readable at the checked serializer entry. -/
theorem SigningEncoder.images
    (enc : SigningEncoder tx i hash signature.data method x c y)
    (writer : SigningWriter tx i hash signature.data method w g x)
    (site : LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20) : PoolImages y.mem := by
  exact SigningEncoder.imagesOfLayout enc writer site cut exit entry start copy ready
    (.fixture site.tx unlock size input)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
