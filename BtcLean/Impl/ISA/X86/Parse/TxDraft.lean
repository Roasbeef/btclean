import BtcLean.Impl.ISA.RV64.Parse.FullLayout
import BtcLean.Impl.ISA.RV64.Parse.TxDraft
import BtcLean.Impl.ISA.X86.Parse.TxMid

/-!
  # A transaction before its lock time on x86-64

  Every form of the encoding reaches the same code for the lock time, with all
  other parts of the transaction in the two vectors on the stack.

  Checked claims:
  * `TxDraft`: the state of the reader at that code.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (Made TxFits decodeRest fullLayout outputLayout vectorLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- All parts of the transaction but the lock time are in memory. The decoder
of the specification has only the lock time left to read. The bytes `tail` are
those behind the version. -/
structure TxDraft (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (most : Nat)
    (tail : List UInt8) (c : Nat) (rest : List UInt8) (xs : List SegwitInput) (ys : List TxOut)
    (make : UInt32 → Tx) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state between two calls. -/
  mid : TxMid p lib H fs kind v l r m a b size q ver c rest heap
  /-- The inputs with their witness stacks. -/
  ins : Made H (vectorLayout fullLayout) (H.taken m) (r 4 - 120#64) xs heap
  /-- The outputs. -/
  outs : Made H (vectorLayout outputLayout) (H.taken m) (r 4 - 96#64) ys heap
  /-- The decoder has only the lock time left. -/
  plan : decodeRest ver tail = (Codec.decode (α := UInt32) rest).map fun z => (make z.1, z.2)
  /-- The parts of the transaction. -/
  fits : ∀ time, TxFits (make time) ver xs ys time
  /-- The room that is left. -/
  paid : c + 3 * rest.length ≤ most
  /-- Every step takes bytes. -/
  less : rest.length ≤ tail.length
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 312#64
  /-- The direction flag is clear. -/
  df : Forward u

/-- The code has reached the lock time, or it has refused the transaction. -/
def TxDrafted (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (most : Nat)
    (tail : List UInt8) (t : State) : Prop :=
  (∃ c rest xs ys make, t.pc = coreAMD64ReadTxBase + 481#64 ∧ t.fsBase = fs ∧
    TxDraft p lib H fs kind v l r m a b size q ver most tail c rest xs ys make t.regs t.mem) ∨
  (decodeRest ver tail = none ∧ Thrown t)

end BtcLean.Impl.ISA.X86.Parse
