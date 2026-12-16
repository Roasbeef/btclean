import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashImages

/-!
  # The executable SHA routines and their descriptors

  Checked claims:
  * The loaded record type and method table are available together.
  * The driver has executable access to all three SHA methods and
    the linked type assertion.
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

/-- The allocator's type and its associated pointer type agree
on the installed 120-byte digest layout. -/
theorem DriverImages.info (images : DriverImages m) :
    TxTypeInfo m btcdAMD64ShaDigestTypeBase btcdAMD64ShaDigestPointerTypeBase 120 0 :=
  ShaTypeInfo.amd64 (images.symbol 5 rfl).1 (images.symbol 6 rfl).1

/-- The assertion's target interface and the concrete hash methods
are read from the same reached memory. -/
theorem DriverImages.writer (images : DriverImages m) :
    WriterInfo m btcdAMD64ShaDigestPointerTypeBase btcdAMD64WriterTypeBase btcdAMD64HashITabBase
      btcdAMD64WriterITabBase btcdAMD64WriterAssertBase btcdAMD64EmptyAssertCache
      btcdAMD64ShaResetBase btcdAMD64ShaSumBase btcdAMD64ShaWriteBase :=
  WriterInfo.amd64 (images.symbol 6 rfl).1 (images.symbol 4 rfl).1 (images.symbol 8 rfl).1
    (images.symbol 7 rfl).1 (images.symbol 9 rfl).1

private theorem extend {base : Word} {data : Array (BitVec 8)}
    (images : Loaded live old m base data (UserSpan permissions.readable base data.size))
    (allow : ∀ a : Word, base.toNat ≤ a.toNat → a.toNat < base.toNat + data.size →
      permissions.executable a ∨ HashText a) :
    Loaded live old m base data
      (UserSpan (hashAccess permissions).executable base data.size) := by
  refine ⟨images.1, ⟨images.2.1.1, ?_⟩, images.2.2⟩
  intro j hj
  have valid := images.2.1.1
  refine ⟨(images.2.1.2 j hj).1, (hashOriginal.exactAccess.1 _).mpr (allow _ ?_ ?_)⟩
  all_goals
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The mapped TypeAssert routine is executable throughout its linked range. -/
theorem DriverImages.typeAssert (images : DriverImages m) :
    Loaded live old m btcdAMD64TypeAssertBase btcdAMD64TypeAssert
      (UserSpan (hashAccess permissions).executable btcdAMD64TypeAssertBase
        btcdAMD64TypeAssert.size) := by
  have lo : 0x400000 ≤ btcdAMD64TypeAssertBase.toNat := by decide
  have hi : btcdAMD64TypeAssertBase.toNat + btcdAMD64TypeAssert.size ≤ 0x800000 := by
    decide +kernel
  exact extend (images.symbol 0 rfl) fun _ a b => .inl ⟨lo.trans a, b.trans_le hi⟩

/-- The mapped ShaReset routine is executable throughout its linked range. -/
theorem DriverImages.shaReset (images : DriverImages m) :
    Loaded live old m btcdAMD64ShaResetBase btcdAMD64ShaReset
      (UserSpan (hashAccess permissions).executable btcdAMD64ShaResetBase
        btcdAMD64ShaReset.size) :=
  extend (images.symbol 1 rfl) fun _ a b => .inr (.inl ⟨a, b⟩)

/-- The mapped ShaWrite routine is executable throughout its linked range. -/
theorem DriverImages.shaWrite (images : DriverImages m) :
    Loaded live old m btcdAMD64ShaWriteBase btcdAMD64ShaWrite
      (UserSpan (hashAccess permissions).executable btcdAMD64ShaWriteBase
        btcdAMD64ShaWrite.size) :=
  extend (images.symbol 2 rfl) fun _ a b => .inr (.inr (.inr ⟨a, b⟩))

/-- The mapped ShaSum routine is executable throughout its linked range. -/
theorem DriverImages.shaSum (images : DriverImages m) :
    Loaded live old m btcdAMD64ShaSumBase btcdAMD64ShaSum
      (UserSpan (hashAccess permissions).executable btcdAMD64ShaSumBase
        btcdAMD64ShaSum.size) :=
  extend (images.symbol 3 rfl) fun _ a b => .inr (.inr (.inl ⟨a, b⟩))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
