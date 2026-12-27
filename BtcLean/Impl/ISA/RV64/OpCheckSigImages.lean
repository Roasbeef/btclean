import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.RV64.OpCheckSigStatic

/-!
  # The linked data of the RV64 CHECKSIG opcode before NewEngine runs
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The type descriptors and constants of the opcode. -/
def datas : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType),
    (btcdRV64TrueTypeBase, btcdRV64TrueType)] ++ (SigParse.data ++ Legacy.types)

/-- All linked code that the opcode runs. -/
def codes : List (Word × Array (BitVec 8)) :=
  (btcdRV64NipNBase, btcdRV64NipN) :: (texts ++ SigParse.texts)

/-- The code, constants and globals of the opcode, and the bound of the stack. -/
structure Images (p : Permissions) (H : GoHeap) (live : Word → Prop) (old : Word) (S V E : Service)
    (a : StackArea) (thread : Word) (m : Memory) : Prop where
  /-- The hash call, the secp256k1 package and errors.As. -/
  services : ∀ s ∈ [S, V, E], ∀ x, s.image x → Far p live old x ∧ m x = s.bytes x
  /-- The type descriptors and constants. -/
  data : ∀ t ∈ datas, Span (Far p live old) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code. -/
  code : ∀ t ∈ codes, Loaded live old m t.1 t.2 (TextAccess p t.1 t.2.size)
  /-- The pointer to the opcode table. -/
  slot : Span (Far p live old) btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span (Far p live old) btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span (Far p live old) btcdRV64SuccessBase 256
  /-- The processor flag selects the scalar comparison. -/
  scalar : Far p live old vectorFlag ∧ m vectorFlag = 0
  /-- The write barrier is off. -/
  barrier : Span (Far p live old) btcdRV64Barrier 4 ∧ readLE m btcdRV64Barrier 4 = 0
  /-- The stack bound of the goroutine. -/
  guard : Span (Far p live old) (thread + 16) 8 ∧ (thread + 16).toNat % 8 = 0
  /-- The stack has room for the opcode. -/
  bound : (readLE m (thread + 16) 8).toNat + a.depth ≤ a.sp.toNat
  /-- The byte that the hash functions set. -/
  mark : H.marks → H.Marked p thread (readLE m (thread + 16) 8).toNat

end BtcLean.Impl.ISA.RV64.OpCheckSig
