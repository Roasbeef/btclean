import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.Objects.ItemAt

/-!
# The arguments of Core's count for a witness program

`WitnessSigOps(int witversion, const std::vector<unsigned char>& witprogram,
const CScriptWitness& witness)` gets the version in A0, the vector with the
program at A1 and the witness of the input at A2.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A call of the function. It uses 4208 bytes of stack. -/
structure ItemSite (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (v : Nat)
    (program : List UInt8) (b : Word) (c : Nat) (witness : List (List UInt8)) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208)
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - 4208#64) 4208
  /-- The version. -/
  version : r 10 = BitVec.ofNat 64 v
  /-- It is a small number. -/
  few : v < 17
  /-- The object of the vector. -/
  object : Shown p.readable 8 (r 11, 24)
  /-- The vector with the program. -/
  vector : ByteVector p H (r 11) program b c m
  /-- The stack is apart from the vector. -/
  off : Apart (r 2 - 4208#64, 4208) (r 11, 24)
  /-- The witness. -/
  items : StackAt p (r 12) witness m
  /-- Its last item is not too long. -/
  small : (witness.getLast?.getD []).length ≤ largeLimit
  /-- There is room for a copy of the last item. -/
  room : ∃ k, H.room m (k + (witness.getLast?.getD []).length)

end BtcLean.Impl.ISA.RV64.Chain
