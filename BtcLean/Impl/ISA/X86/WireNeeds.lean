import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.WireServes

/-!
  # What btcd's wire writers rely on, on x86-64

  The writers call each other and the Write method behind their io.Writer.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Wire (Port)

/-- The code of the Write method of the digest and of the writers. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64ShaWriteBase, btcdAMD64ShaWrite),
    (btcdAMD64WriteVarIntBufBase, btcdAMD64WriteVarIntBuf),
    (btcdAMD64WriteVarBytesBufBase, btcdAMD64WriteVarBytesBuf),
    (btcdAMD64WriteOutPointBufBase, btcdAMD64WriteOutPointBuf),
    (btcdAMD64WriteTxInBufBase, btcdAMD64WriteTxInBuf),
    (btcdAMD64WriteTxOutBufBase, btcdAMD64WriteTxOutBuf),
    (btcdAMD64TxEncodeBodyBase, btcdAMD64TxEncodeBody)]

/-- The code of the writers alone. -/
def bodies : List (Word × Array (BitVec 8)) := texts.tail

/-- The code of the writers is loaded. Every address with a permission is a
user address. -/
def Codes (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Canonical p ∧ ∀ t ∈ bodies, Linked p I start t

/-- The code is loaded, and the library serves the calls of the digest with
`d` bytes of stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- Every address with a permission is a user address. -/
  user : Canonical p
  /-- The code of the digest and of the writers. -/
  code : ∀ t ∈ texts, Linked p I start t
  /-- The methods of the digest. -/
  calls : ShaWrites p lib H d fee

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee : Nat} {I : Word → Prop}
  {start : Memory} {w : Port}

/-- The code of the writers alone. -/
theorem Needs.codes (h : Needs p lib H d fee I start) : Codes p I start :=
  ⟨h.user, fun t mem => h.code t (List.mem_of_mem_tail mem)⟩

/-- The services of a digest. -/
theorem Needs.serves (h : Needs p lib H d fee I start) (plain : w.kind = .digest) :
    w.Serves p lib H d I start := by
  obtain ⟨tab, o, owns, kind⟩ := w
  obtain rfl : kind = .digest := plain
  exact ⟨h.code _ (.head _), fee, h.calls⟩

end BtcLean.Impl.ISA.X86.Wire
