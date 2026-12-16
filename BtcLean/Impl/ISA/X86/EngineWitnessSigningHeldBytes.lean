import BtcLean.Impl.ISA.X86.EngineWitnessSigningHeldData

/-!
  # Source scripts around the digest buffer

  Checked claims:
  * The two possible signing programs fit below the buffer.
    Both script storage and the live transaction layout survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {hash sig : List UInt8} {w : State}

/-- The original external regions survive the lower and upper
temporary stores and the write to the new 32-byte result. -/
theorem SigningHeld.kept (held : SigningHeld m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n access safe
  refine held x n (outside (by decide) (by decide) access safe)
    (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have lo := (access.2 j hj).1
  have upper : 0x4000000 ≤ singlePtr.toNat := by decide
  have fit : singlePtr.toNat + 32 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- Both possible program addresses are outside the lower scratch
and below the first fresh byte of this allocation. -/
theorem SigningHeld.program (held : SigningHeld w.mem heap)
    (copied : CloneCopied body i method ptr code a b z)
    (ready : SigningReady body i method ptr code.length z w)
    (store : ptr = if sig = hash then deletedPtr else 0x9000)
    (short : code.length ≤ 25)
    (j : Nat) (hj : j < code.length) :
    heap (ptr + word j) = code[j].toBitVec := by
  have lo := copied.address.1
  have hi : ptr.toNat + code.length ≤ singlePtr.toNat := by
    rw [store]
    split <;> exact (Nat.add_le_add_left short _).trans (by decide)
  have width : (word j).toNat = j := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have plus : (ptr + word j).toNat = ptr.toNat + (word j).toNat :=
    BitVec.toNat_add_of_lt (by have := copied.address.2; omega)
  have a : (signingSP + 240).toNat ≤ 0x9000 := by decide
  have eq := held.read (x := ptr + word j) (n := 1) (.inr (by omega))
  rw [BtcLean.Impl.Btcd.RiscV.readByte, BtcLean.Impl.Btcd.RiscV.readByte] at eq
  have same : heap (ptr + word j) = w.mem (ptr + word j) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  exact same.trans ((ready.frame.byte lo copied.address.2 j hj).trans (copied.program j hj))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
