import BtcLean.Impl.ISA.TxTypeInfo
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # The digest record allocated by the Go hash driver

  The allocation uses the concrete record descriptor. The interface
  points to the separate pointer descriptor for the same record.

  Checked claims:
  * Both pinned record types describe 120 bytes without pointers.
  * Their aligned pointer types name those records as their elements.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

variable {m : Memory}

/-- The mapped x86-64 record has 120 pointer-free bytes. Its mapped
pointer descriptor names the same record. -/
theorem ShaTypeInfo.amd64
    (body : Text.Mapped btcdAMD64ShaDigestTypeBase btcdAMD64ShaDigestType m)
    (target : Text.Mapped btcdAMD64ShaDigestPointerTypeBase btcdAMD64ShaDigestPointerType m) :
    TxTypeInfo m btcdAMD64ShaDigestTypeBase btcdAMD64ShaDigestPointerTypeBase 120 0 :=
  TxTypeInfo.of_mapped body target rfl rfl (by decide +kernel) (by decide +kernel)

/-- The mapped RV64 record has 120 pointer-free bytes. Its mapped
pointer descriptor names the same record. -/
theorem ShaTypeInfo.rv64
    (body : Text.Mapped btcdRV64ShaDigestTypeBase btcdRV64ShaDigestType m)
    (target : Text.Mapped btcdRV64ShaDigestPointerTypeBase btcdRV64ShaDigestPointerType m) :
    TxTypeInfo m btcdRV64ShaDigestTypeBase btcdRV64ShaDigestPointerTypeBase 120 0 :=
  TxTypeInfo.of_mapped body target rfl rfl (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA
