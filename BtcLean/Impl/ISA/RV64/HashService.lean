import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The needs of an external RV64 routine

  Some callees stay outside the proof. A service gives the depth of the stack
  that such a callee uses, what it takes from the heap, and its code and
  constants.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead
open BtcLean.Serialize

/-- What the hash call needs from the machine around it. -/
structure Service where
  /-- The depth of the stack that the call and its callees use. -/
  depth : Nat
  /-- What the call takes from the heap. -/
  fee : Nat
  /-- The addresses of its code and constants. -/
  image : Word → Prop
  /-- The contents of its code and constants. -/
  bytes : Word → BitVec 8
  /-- The signature caches with which the call may run, for inputs with their
  values. Only the check of a signature takes one. The default is no cache. -/
  allows : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0
  /-- It may run without a cache. -/
  bare : ∀ I m, allows I m 0 := by exact fun _ _ => rfl

end BtcLean.Impl.ISA.RV64.Digest
