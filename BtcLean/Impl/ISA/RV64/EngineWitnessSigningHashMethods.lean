import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashImages
import BtcLean.Impl.ISA.ShaTypeInfo
import BtcLean.Impl.ISA.WriterInfo

/-!
  # The digest type, writer assertion and linked methods

  Checked claims:
  * All seven executable ranges fit the original code image.
  * The actual record and interface descriptors supply the digest type.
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

/-- Both loaded digest descriptors specify the same pointer-free record. -/
theorem DriverImages.info (images : DriverImages m) :
    TxTypeInfo m btcdRV64ShaDigestTypeBase btcdRV64ShaDigestPointerTypeBase 120 0 :=
  ShaTypeInfo.rv64 (images.symbol 8 rfl).1 (images.symbol 9 rfl).1

/-- The concrete pointer type, method table and io.Writer assertion
belong to the same reached memory as the allocation. -/
theorem DriverImages.writer (images : DriverImages m) :
    WriterInfo m btcdRV64ShaDigestPointerTypeBase btcdRV64WriterTypeBase btcdRV64HashITabBase
      btcdRV64WriterITabBase btcdRV64WriterAssertBase btcdRV64EmptyAssertCache
      btcdRV64ShaResetBase btcdRV64ShaSumBase btcdRV64ShaWriteBase :=
  WriterInfo.rv64 (images.symbol 9 rfl).1 (images.symbol 7 rfl).1 (images.symbol 11 rfl).1
    (images.symbol 10 rfl).1 (images.symbol 12 rfl).1

private theorem linked {a : Word} {bytes : Array (BitVec 8)}
    (images : DriverImages m) (j : Nat) (idx : driverImages[j]? = some (.image a bytes))
    (fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000) :
    Loaded live old m a bytes (TextAccess permissions a bytes.size) := by
  have data := images.symbol j idx
  refine ⟨data.1, ⟨fit.1, interval (by omega) ?_⟩, data.2.2⟩
  intro x lo hi
  exact ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩

/-- The linked TypeAssert range is executable under the original permissions. -/
theorem DriverImages.typeAssert (images : DriverImages m) :
    Loaded live old m btcdRV64TypeAssertBase btcdRV64TypeAssert
      (TextAccess permissions btcdRV64TypeAssertBase btcdRV64TypeAssert.size) :=
  linked images 0 rfl (by decide +kernel)

/-- The linked TypeAssertTrampoline range is executable under the original permissions. -/
theorem DriverImages.typeAssertTrampoline (images : DriverImages m) :
    Loaded live old m btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertTrampoline
      (TextAccess permissions btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertTrampoline.size) :=
  linked images 1 rfl (by decide +kernel)

/-- The linked ShaResetTrampoline range is executable under the original permissions. -/
theorem DriverImages.shaResetTrampoline (images : DriverImages m) :
    Loaded live old m btcdRV64ShaResetTrampolineBase btcdRV64ShaResetTrampoline
      (TextAccess permissions btcdRV64ShaResetTrampolineBase btcdRV64ShaResetTrampoline.size) :=
  linked images 2 rfl (by decide +kernel)

/-- The linked ShaSumTrampoline range is executable under the original permissions. -/
theorem DriverImages.shaSumTrampoline (images : DriverImages m) :
    Loaded live old m btcdRV64ShaSumTrampolineBase btcdRV64ShaSumTrampoline
      (TextAccess permissions btcdRV64ShaSumTrampolineBase btcdRV64ShaSumTrampoline.size) :=
  linked images 3 rfl (by decide +kernel)

/-- The linked ShaReset range is executable under the original permissions. -/
theorem DriverImages.shaReset (images : DriverImages m) :
    Loaded live old m btcdRV64ShaResetBase btcdRV64ShaReset
      (TextAccess permissions btcdRV64ShaResetBase btcdRV64ShaReset.size) :=
  linked images 4 rfl (by decide +kernel)

/-- The linked ShaWrite range is executable under the original permissions. -/
theorem DriverImages.shaWrite (images : DriverImages m) :
    Loaded live old m btcdRV64ShaWriteBase btcdRV64ShaWrite
      (TextAccess permissions btcdRV64ShaWriteBase btcdRV64ShaWrite.size) :=
  linked images 5 rfl (by decide +kernel)

/-- The linked ShaSum range is executable under the original permissions. -/
theorem DriverImages.shaSum (images : DriverImages m) :
    Loaded live old m btcdRV64ShaSumBase btcdRV64ShaSum
      (TextAccess permissions btcdRV64ShaSumBase btcdRV64ShaSum.size) :=
  linked images 6 rfl (by decide +kernel)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
