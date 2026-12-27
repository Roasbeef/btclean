import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Spend.KeyShape
import BtcLean.Script.Spend.SignatureCache

/-!
  # The operands of a signature check in memory

  A verifier of Core's caching checker gets the addresses of the signature
  hash, the key and the signature. These functions read the operands from
  memory.

  Checked claims:
  * A key with the announced length and a vector are read as they were stored.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open ShaReply (argument)
open Spend (HasKeyShape keySize)

/-- The bytes of the key at this address. The first byte announces their
number. -/
def keyBytes (m : Memory) (key : Word) : List UInt8 :=
  argument m key (word (keySize (UInt8.ofBitVec (m key))))

/-- The bytes of the vector at this address. Its first two words are the start
and the end of its data. -/
def vectorBytes (m : Memory) (vec : Word) : List UInt8 :=
  argument m (readLE m vec 8) (readLE m (vec + 8#64) 8 - readLE m vec 8)

variable {m : Memory} {a vec : Word} {key bytes : List UInt8}

/-- A key with the announced length is read back. -/
theorem keyBytes_eq (shape : HasKeyShape key) (at_ : argument m a (word key.length) = key) :
    keyBytes m a = key := by
  cases key with
  | nil => exact absurd shape id
  | cons tag rest =>
    have size : (tag :: rest).length = keySize tag := shape
    have small : keySize tag < 2 ^ 64 := by unfold keySize; split_ifs <;> decide
    have first : UInt8.ofBitVec (m a) = tag := by
      have len : 0 < (word (tag :: rest).length).toNat := by
        rw [word, BitVec.toNat_ofNat, size, Nat.mod_eq_of_lt small, ← size]
        exact Nat.succ_pos _
      have head := congrArg (·[0]?) at_
      rw [argument, List.getElem?_ofFn, dite_eq_left len, List.getElem?_cons_zero,
        Option.some.injEq] at head
      rw [← head]
      exact congrArg (fun x => UInt8.ofBitVec (m x)) (BitVec.add_zero a).symm
    rw [keyBytes, first, ← size]
    exact at_

/-- The data of a vector is read back. -/
theorem vectorBytes_eq (first : readLE m vec 8 = a)
    (last : readLE m (vec + 8#64) 8 = a + word bytes.length)
    (at_ : argument m a (word bytes.length) = bytes) : vectorBytes m vec = bytes := by
  rw [vectorBytes, first, last, BitVec.add_comm, BitVec.add_sub_cancel]
  exact at_

end BtcLean.Impl.ISA.Core
