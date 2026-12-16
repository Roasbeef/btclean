import BtcLean.Impl.ISA.RV64.EngineWitnessSigningPoolImages

/-!
  # The RV64 serializer channel and method targets

  Checked claims:
  * All nine code images lie within the original executable intervals.
  * The handle modeled at the initialized global cannot be zero.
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

private theorem linked {a : Word} {bytes : Array (BitVec 8)}
    (images : PoolImages m) (j : Nat) (idx : channelImages[j]? = some (.image a bytes))
    (fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000) :
    Loaded live old m a bytes (TextAccess permissions a bytes.size) := by
  have data := images.symbol j idx
  refine ⟨data.1, ⟨fit.1, interval (by omega) ?_⟩, data.2.2⟩
  intro x lo hi
  exact ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩

/-- The nonblocking return of the buffer is installed with execute access. -/
theorem PoolImages.selectSend (images : PoolImages m) :
    Loaded live old m btcdRV64SelectSendBase btcdRV64SelectSend
      (TextAccess permissions btcdRV64SelectSendBase
        btcdRV64SelectSend.size) :=
  linked images 0 rfl (by decide +kernel)

/-- The nonblocking request for a buffer is installed with execute access. -/
theorem PoolImages.selectRecv (images : PoolImages m) :
    Loaded live old m btcdRV64SelectRecvBase btcdRV64SelectRecv
      (TextAccess permissions btcdRV64SelectRecvBase
        btcdRV64SelectRecv.size) :=
  linked images 1 rfl (by decide +kernel)

/-- The encoding of the signing method is installed with execute access. -/
theorem PoolImages.binaryWrite (images : PoolImages m) :
    Loaded live old m btcdRV64BinaryWriteBase btcdRV64BinaryWrite
      (TextAccess permissions btcdRV64BinaryWriteBase
        btcdRV64BinaryWrite.size) :=
  linked images 2 rfl (by decide +kernel)

/-- The linked value size helper is executable in the caller. -/
theorem PoolImages.binaryDataSize (images : PoolImages m) :
    Loaded live old m btcdRV64BinaryDataSizeBase btcdRV64BinaryDataSize
      (TextAccess permissions btcdRV64BinaryDataSizeBase
        btcdRV64BinaryDataSize.size) :=
  linked images 4 rfl (by decide +kernel)

/-- The caller can execute the linked fast value encoder. -/
theorem PoolImages.binaryFast (images : PoolImages m) :
    Loaded live old m btcdRV64BinaryFastBase btcdRV64BinaryFast
      (TextAccess permissions btcdRV64BinaryFastBase
        btcdRV64BinaryFast.size) :=
  linked images 3 rfl (by decide +kernel)

/-- The linked little-endian uint32 method is executable. -/
theorem PoolImages.putUint32 (images : PoolImages m) :
    Loaded live old m btcdRV64PutUint32Base btcdRV64PutUint32
      (TextAccess permissions btcdRV64PutUint32Base
        btcdRV64PutUint32.size) :=
  linked images 5 rfl (by decide +kernel)

/-- The loaded little-endian method table selects the linked
uint32 encoder through the slot at byte offset 32. -/
theorem PoolImages.putUint32Slot (images : PoolImages m) :
    readLE m (btcdRV64LittleEndianITabBase + 32) 8 = btcdRV64PutUint32Base := by
  have table := (images.symbol (base := btcdRV64LittleEndianITabBase)
    (bytes := btcdRV64LittleEndianITab) 10 rfl).1
  simp only [readLE]
  erw [table 32 (by decide), table 33 (by decide), table 34 (by decide),
    table 35 (by decide), table 36 (by decide), table 37 (by decide),
    table 38 (by decide), table 39 (by decide)]
  decide +kernel

/-- The receive trampoline is installed with execute access. -/
theorem PoolImages.selectRecvTrampoline (images : PoolImages m) :
    Loaded live old m btcdRV64SelectRecvTrampolineBase btcdRV64SelectRecvTrampoline
      (TextAccess permissions btcdRV64SelectRecvTrampolineBase
        btcdRV64SelectRecvTrampoline.size) :=
  linked images 6 rfl (by decide +kernel)

/-- The send trampoline is installed with execute access. -/
theorem PoolImages.selectSendTrampoline (images : PoolImages m) :
    Loaded live old m btcdRV64SelectSendTrampolineBase btcdRV64SelectSendTrampoline
      (TextAccess permissions btcdRV64SelectSendTrampolineBase
        btcdRV64SelectSendTrampoline.size) :=
  linked images 7 rfl (by decide +kernel)

/-- The signing method trampoline is installed with execute access. -/
theorem PoolImages.binaryWriteTrampoline (images : PoolImages m) :
    Loaded live old m btcdRV64BinaryWriteTrampolineBase btcdRV64BinaryWriteTrampoline
      (TextAccess permissions btcdRV64BinaryWriteTrampolineBase
        btcdRV64BinaryWriteTrampoline.size) :=
  linked images 8 rfl (by decide +kernel)

/-- The installed global cannot be the original zero word in the BSS. -/
theorem PoolImages.initialized (images : PoolImages m) :
    readLE m btcdRV64BinarySerializer 8 ≠ 0 := by
  rw [images.channel]
  exact SerializerChannel.addresses.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
