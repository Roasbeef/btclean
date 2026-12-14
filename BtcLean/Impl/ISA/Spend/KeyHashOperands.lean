import BtcLean.Impl.ISA.DigestEqual
import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashPushed
import BtcLean.Impl.ISA.X86.EngineWitnessKeyHashPushed
import BtcLean.Impl.ISA.RV64.VerifyKeyHashRest
import BtcLean.Impl.ISA.X86.VerifyUnlockHashReturned

/-!
  # Reading the two P2PKH hash operands in each client

  btcd has pushed the commitment above the computed digest.
  Core has a local vector and an unread direct push. On both
  paths each operand already has a concrete memory address.

  Checked claims:
  * The two 20-byte reads recover HASH160 of the supplied key
    and the commitment from the locking script.
  * Equality at all 20 offsets is equivalent to equality of
    those two independent byte lists.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer (word)
open Core.SequencePool (reader)
open RV64.EngineWitness (window)

variable {i count : Nat} {sig hash : List UInt8} {signature key : Token}
  {ptr address array fresh : Word} {m : Memory} {a b : Word}

/-- The two reads are the digest of the selected public key and the
committed bytes. Comparing the live ranges has the same truth value
as comparing the two byte lists. -/
def Operands (m : Memory) (a b : Word) (hash : List UInt8) (key : Token) : Prop :=
  ShaReply.argument m a 20 = Hash160.hash160 key.data ∧
  ShaReply.argument m b 20 = hash ∧
  ((∀ j : Nat, j < 20 → m (a + word j) = m (b + word j)) ↔
    Hash160.hash160 key.data = hash)

/-- Two bytewise readbacks of the specified length suffice to identify
both slices and the result of their equality test. -/
theorem operands (size : hash.length = 20)
    (left : ∀ j (hj : j < (Hash160.hash160 key.data).length),
      m (a + word j) = (Hash160.hash160 key.data)[j].toBitVec)
    (right : ∀ j (hj : j < hash.length), m (b + word j) = hash[j].toBitVec) :
    Operands m a b hash key := by
  have length := Hash160.hash160_length key.data
  exact ⟨ShaReply.reads (by rw [length]; rfl) (by omega) left,
    ShaReply.reads (by rw [size]; rfl) (by omega) right,
    DigestEqual.agrees size left right⟩

/-- The RV64 btcd push leaves the digest allocation and the script
slice equal exactly when the key matches the commitment. -/
theorem rvGoOperands {v w : BtcLean.Impl.Btcd.RiscV.State}
    (size : hash.length = 20)
    (done : RV64.EngineWitness.KeyHash.PushedHash m i sig hash signature key v w) :
    Operands w.mem (window 4) 0x9003 hash key :=
  operands size done.2.2.1.digest done.2.2.2.2.2.1

/-- The x86-64 btcd push leaves the same two operands in the
digest allocation and the original script. -/
theorem xGoOperands {v w : X86.State} (size : hash.length = 20)
    (done : X86.EngineWitness.KeyHash.PushedHash m sig hash signature key v w) :
    Operands w.mem (window 4) 0x9003 hash key := by
  obtain ⟨_, _, _, _, _, items, _, right, _⟩ := done
  exact operands size items.digest right

/-- The byte after Core's pending push opcode is the start of the
20-byte locking commitment. -/
theorem coreOperands {vec : Word} (size : hash.length = 20)
    (digest : Core.Output.Holds m vec (reader 20) (reader 20 + 20)
      (Hash160.hash160 key.data))
    (rest : Core.ScriptRange m (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172]))) :
    Operands m (reader 20) 0x10003 hash key := by
  refine operands size digest.2 (fun j hj => ?_)
  have byte := rest.contents (j + 1) (by simp; omega)
  rw [show word (j + 1) = 1 + word j by
    rw [word, word, BitVec.ofNat_add, BitVec.add_comm]; rfl, ← BitVec.add_assoc,
    List.getElem_cons_succ, List.getElem_append_left hj] at byte
  exact byte

end BtcLean.Impl.ISA.Spend.KeyHashFixture
