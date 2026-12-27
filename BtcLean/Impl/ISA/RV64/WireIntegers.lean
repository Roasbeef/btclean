import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.BinaryWriterImages
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.WireInteger

/-!
  # The code for the integers of binary.Write on RV64

  encoding/binary compares the hash in the descriptor of a type with a tree of
  constants. The case of a type calls a method of the byte order.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Wire (Integer)

namespace Integer

/-- The method of the byte order that stores a value. -/
def put : Integer → Word × Array (BitVec 8)
  | .uint32 | .int32 => (btcdRV64PutUint32Base, btcdRV64PutUint32)
  | .int64 => (btcdRV64PutUint64Base, btcdRV64PutUint64)

/-- The offset of this method in the table of the byte order. -/
def method : Integer → Word
  | .uint32 | .int32 => 32
  | .int64 => 40

/-- The type descriptor. -/
def type : Integer → Word × Array (BitVec 8)
  | .uint32 => (btcdRV64Uint32TypeBase, btcdRV64Uint32Type)
  | .int32 => (btcdRV64Int32TypeBase, btcdRV64Int32Type)
  | .int64 => (btcdRV64Int64TypeBase, btcdRV64Int64Type)

/-- The hash in the type descriptor. -/
def hash : Integer → Word
  | .uint32 => 0x16d806e3
  | .int32 => 0x9412c3fa
  | .int64 => 0x66292243

/-- The case in intDataSize. -/
def sized : Integer → Word
  | .uint32 | .int32 => btcdRV64BinaryDataSizeBase + 1074
  | .int64 => btcdRV64BinaryDataSizeBase + 1110

/-- The case in encodeFast. -/
def chosen : Integer → Word
  | .uint32 => btcdRV64BinaryFastBase + 1266
  | .int32 => btcdRV64BinaryFastBase + 274
  | .int64 => btcdRV64BinaryFastBase + 1414

/-- The return address of the call in this case. -/
def after : Integer → Word
  | .uint32 => btcdRV64BinaryFastBase + 1288
  | .int32 => btcdRV64BinaryFastBase + 296
  | .int64 => btcdRV64BinaryFastBase + 1436

/-- The constants in memory on the way to the case. -/
def bounds : Integer → List (Word × Array (BitVec 8))
  | .int32 => [(btcdRV64BinaryLowHashBase, btcdRV64BinaryLowHash),
      (btcdRV64BinaryHighHashBase, btcdRV64BinaryHighHash)]
  | _ => []

/-- The method, the descriptor and the constants are loaded. -/
structure Loaded (n : Integer) (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- The method of the byte order. -/
  code : Linked p I start (put n)
  /-- The type descriptor. -/
  type : Constant p I start (type n)
  /-- The constants. -/
  bounds : ∀ t ∈ bounds n, Constant p I start t

/-- The type descriptor holds the hash. -/
theorem hash_eq {m : Memory} (n : Integer) (h : Mapped (type n).1 (type n).2 m) :
    readLE m ((type n).1 + 16) 4 = hash n := by
  cases n <;> exact (readText (by decide +kernel) h 16 4 (by decide +kernel)).trans
    (by decide +kernel)

/-- The method table of the byte order names the method. -/
theorem order_method {m : Memory} (n : Integer)
    (h : Mapped btcdRV64LittleEndianITabBase btcdRV64LittleEndianITab m) :
    readLE m (btcdRV64LittleEndianITabBase + method n) 8 = (put n).1 := by
  cases n
  · exact (readText (by decide +kernel) h 32 8 (by decide +kernel)).trans (by decide +kernel)
  · exact (readText (by decide +kernel) h 32 8 (by decide +kernel)).trans (by decide +kernel)
  exact (readText (by decide +kernel) h 40 8 (by decide +kernel)).trans (by decide +kernel)

end Integer

end BtcLean.Impl.ISA.RV64.Wire
