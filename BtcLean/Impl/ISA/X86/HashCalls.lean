import BtcLean.Crypto.Ripemd160
import BtcLean.Crypto.Sha1
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.HashRoutine
import BtcLean.Impl.ISA.X86.PayToHashDigest
import BtcLean.Impl.ISA.X86.ShaCalls

/-!
  # The library calls of the hash opcodes on x86-64

  The hash opcodes call crypto/sha1.Sum, scriptcrypto.Ripemd160 and
  runtime.newobject for an array of 32 bytes. Their own code stays outside the
  proof. This module states what each call needs and what it does.

  Checked claims:
  * SHA-256 and HASH160 are hash routines by the contracts of other modules.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the three calls. The allocator may use `d` bytes of
stack. Each hash function may use `depth` bytes and takes at most `fee` from the
heap. -/
structure HashCalls (p : Permissions) (lib : Library) (H : GoHeap) (d depth fee : Nat) :
    Prop where
  /-- The allocator returns a new array of 32 bytes. -/
  create : ArrayRoutine p lib H (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type) 32 d
  /-- scriptcrypto.Ripemd160 returns the digest of a slice. -/
  ripemd : ∀ I start, HashRoutine p lib H I start (btcdAMD64Ripemd160Base, btcdAMD64Ripemd160) 20
    depth fee Ripemd160.ripemd160
  /-- crypto/sha1.Sum does the same with SHA-1. -/
  sha1 : ∀ I start, HashRoutine p lib H I start (btcdAMD64Sha1SumBase, btcdAMD64Sha1Sum) 20 depth
    fee Sha1.sha1

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start : Memory}
  {depth fee : Nat}

/-- crypto/sha256.Sum256 is a hash routine. -/
theorem ShaCalls.routine (calls : ShaCalls p lib H depth fee) :
    HashRoutine p lib H I start (btcdAMD64Sha256Base, btcdAMD64Sha256) 32 depth 0
      Sha256.sha256 := by
  intro s bytes enter at3 fits legal source stored short room
  refine (calls.single I start bytes s enter (by omega) at3 ⟨fits, legal⟩ source ?_).run
    fun t ⟨back, digest, effect⟩ => .done ⟨back, fun i lt => ?_, effect⟩
  · rw [at3]
    exact ShaReply.reads rfl (by omega) stored
  have size := Sha256.sha256_length bytes
  rw [slice_byte digest (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- scriptcrypto.Hash160 is a hash routine. -/
theorem PayToHash.Hashes160.routine (calls : PayToHash.Hashes160 p lib H depth fee) :
    HashRoutine p lib H I start (btcdAMD64Hash160Base, btcdAMD64Hash160) 20 depth fee
      Hash160.hash160 := by
  intro s bytes enter at3 fits legal source stored short room
  have inner := enter.frame.enter (d := depth) (top := 56) le_rfl (show 56 ≤ 64 by decide)
  refine (calls I start s bytes ⟨enter.run, enter.loaded, enter.canonical, inner⟩ at3 fits legal
    (source.enter enter.frame le_rfl (show 56 ≤ 64 by decide)) stored room).run
      fun t ⟨back, digest, effect⟩ => .done ⟨back, digest, effect.mono fun r mem => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

end BtcLean.Impl.ISA.X86
