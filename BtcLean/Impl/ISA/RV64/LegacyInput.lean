import BtcLean.Impl.ISA.RV64.LegacyCall

/-!
  # The inputs of one RV64 calcSignatureHash call

  An input byte can be read, lies outside the stack area of the call and
  belongs to the caller. This module also lists the linked code and the type
  descriptors.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- A byte that the call reads, or must leave alone. -/
structure Input (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (m : Memory)
    (x : Word) : Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It lies outside the stack area of the call. -/
  away : c.Off S x
  /-- A runtime call leaves it alone. -/
  safe : H.Safe c.sp m x

/-- All linked code that the call runs up to the hash. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64NewObjectBase, btcdRV64NewObject)] ++ Separators.texts ++ Clone.texts

/-- The type descriptors that the call passes to the allocator. -/
def types : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteTypeBase, btcdRV64ByteType), (btcdRV64SingleTypeBase, btcdRV64SingleType)] ++
    Clone.types

end BtcLean.Impl.ISA.RV64.Legacy
