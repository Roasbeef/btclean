import BtcLean.Impl.ISA.RV64.BufferRuns
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.ShaCalls
import BtcLean.Impl.ISA.RV64.TagRuns
import BtcLean.Impl.ISA.RV64.WireRuns
import BtcLean.Impl.ISA.RV64.WriteRuns
import BtcLean.Impl.ISA.TaprootImages

/-!
  # The parts of the program that the BIP341 signature hash uses on RV64

  The btcd function calls the allocator, the buffer methods, the digest, the
  wire writers and TaggedHash. This module lists the linked code, the constants
  and the contracts of those calls. They do not depend on the arguments.

  Checked claims:
  * An aligned field of an aligned input can be loaded.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64TaprootSignatureHashBase

/-- The code that the function runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(here, btcdRV64TaprootSignatureHash),
    (btcdRV64WriteDigestExtensionsBase, btcdRV64WriteDigestExtensions),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64NewObjectBase, btcdRV64NewObject),
    (btcdRV64BufferWriteByteTrampolineBase, btcdRV64BufferWriteByteTrampoline),
    (btcdRV64BufferWriteByteBase, btcdRV64BufferWriteByte),
    (btcdRV64BufferWriteTrampolineBase, btcdRV64BufferWriteTrampoline),
    (btcdRV64BufferWriteBase, btcdRV64BufferWrite),
    (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline),
    (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite),
    (btcdRV64WriteOutPointBase, btcdRV64WriteOutPoint),
    (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut),
    (btcdRV64ShaResetTrampolineBase, btcdRV64ShaResetTrampoline),
    (btcdRV64ShaResetBase, btcdRV64ShaReset),
    (btcdRV64TypeAssertTrampolineBase, btcdRV64TypeAssertTrampoline),
    (btcdRV64TypeAssertBase, btcdRV64TypeAssert),
    (btcdRV64ShaSumTrampolineBase, btcdRV64ShaSumTrampoline),
    (btcdRV64ShaSumBase, btcdRV64ShaSum),
    (btcdRV64TaggedHashBase, btcdRV64TaggedHash)]

/-- The constants that the function or its callees read. -/
def constants : List (Word × Array (BitVec 8)) :=
  [(btcdRV64WriterITabBase, btcdRV64WriterITab),
    (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab),
    (btcdRV64Uint32TypeBase, btcdRV64Uint32Type),
    (btcdRV64Int32TypeBase, btcdRV64Int32Type),
    (btcdRV64HashITabBase, btcdRV64HashITab),
    (btcdRV64TapSighashTagBase, btcdRV64TapSighashTag),
    (btcdRV64TapSighashTextBase, btcdRV64TapSighashText),
    (btcdRV64ErrSighashTypeBase, btcdRV64ErrSighashType),
    (btcdRV64ErrSighashSingleBase, btcdRV64ErrSighashSingle)]

/-- The code, the constants and the services. -/
structure Tools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- The code. -/
  texts : ∀ t ∈ texts, Linked p I start t
  /-- The constants. -/
  constants : ∀ t ∈ constants, Constant p I start t
  /-- The type descriptors. -/
  types : ∀ k : GoType, Constant p I start (k.base, k.image)
  /-- The allocator serves its calls. -/
  makes : GoType.Makes p lib H e
  /-- Every run of a method of the buffer appends its argument. -/
  buffer : WriteRuns p lib H e most fee I start
  /-- The digest serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- Every run of a wire writer appends the bytes of its argument. -/
  wire : WireRuns p lib H e fee I start
  /-- Every run of a wire writer for a buffer appends the bytes of its argument. -/
  writers : BufferRuns p lib H e most fee I start
  /-- Every run of TaggedHash returns the tagged hash of its message. -/
  tagged : TagRuns p lib H e most fee I start
  /-- The stack has room for a direct callee. -/
  deep : e ≤ depth

variable {p : Permissions} {a : Word} {I : Word → Prop}

/-- An aligned field of an aligned input. -/
theorem field {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n) (align : a.toNat % 8 = 0)
    (off k : Nat) (fits : off + k ≤ n) (even : k = 4 ∨ k = 8) (at_ : off % k = 0) :
    DataAccess p.readable (a + word off) k ∧ Span I (a + word off) k := by
  have inner := span.field off k fits
  refine ⟨⟨?_, inner.mono fun _ h => h.1⟩, inner.mono fun _ h => h.2⟩
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  rcases even with rfl | rfl <;> omega

end BtcLean.Impl.ISA.RV64.Taproot
