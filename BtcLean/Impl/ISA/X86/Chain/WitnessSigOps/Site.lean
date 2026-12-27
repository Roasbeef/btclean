import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.Objects.ItemAt
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The arguments of Core's count for a witness program on x86-64

`WitnessSigOps(int witversion, const std::vector<unsigned char>& witprogram,
const CScriptWitness& witness)` gets the version in EDI, the vector with the
program at RSI and the witness of the input at RDX.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector StackAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of the function. It uses 4200 bytes of stack. -/
structure ItemSite (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (v : Nat)
    (program : List UInt8) (b : Word) (c : Nat) (witness : List (List UInt8)) (m : Memory) :
    Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4200)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 4200#64) 4208
  /-- The version. -/
  version : (r 7).setWidth 32 = BitVec.ofNat 32 v
  /-- It is a small number. -/
  few : v < 17
  /-- The object of the vector. -/
  object : Shown (reads p) 8 (r 6, 24)
  /-- The vector with the program. -/
  vector : ByteVector (user p) H (r 6) program b c m
  /-- The stack is apart from the vector. -/
  off : Apart (r 4 - 4200#64, 4208) (r 6, 24)
  /-- The witness. -/
  items : StackAt (user p) (r 2) witness m
  /-- Its last item is not too long. -/
  small : (witness.getLast?.getD []).length ≤ largeLimit
  /-- There is room for a copy of the last item. -/
  room : ∃ k, H.room m (k + (witness.getLast?.getD []).length)

end BtcLean.Impl.ISA.X86.Chain
