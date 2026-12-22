import BtcLean.Impl.ISA.RV64.VerifyBackupCommitment
import BtcLean.Impl.ISA.RV64.VerifyNullReader
import BtcLean.Impl.ISA.RV64.VerifyVectorPlacedStore

/-!
  # The commitment push above the digest

  Checked claims:
  * The fourth occupied slot contains the twenty-byte commitment from the original locking script.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State}
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open SequencePool (reader payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u w : State} {fresh : Word}
variable {z y out : State}
open KeyHash (LiteralRead Placed)
open VerifySequencePool (index)

/-- The commitment and the computed digest occupy distinct, live
slots after the same linked reader and spare insertion. -/
structure NullCommitted (flags : Flags) (hash key : List UInt8)
    (array fresh : Word) (s t out w z : State) : Prop where
  /-- This reader starts at the actual digest publication. -/
  published : NullPublished flags hash key array fresh s t out w
  /-- The allocation, copy and depth check use that reader's return. -/
  path : ∃ u, LiteralRead 0 (payload 1) array hash [] key w u lockLive ∧
    Placed 0 (payload 1) array (payload 3) hash [] key u z lockLive
  /-- The allocator records four occupied slots. -/
  depth : index z.mem = 4
  /-- The reader and occupied vector retain separate storage. -/
  store : Eval.Payload.Initial.Slots permissions lockLive z.mem (sp + 56)
    [(0, []), (payload 1, key), (payload 2, Hash160.hash160 key), (payload 3, hash)]
    array 4 (reader 20) 20

/-- From the published digest, the checked interpreter pushes
the twenty-byte literal and passes the stack depth check. -/
theorem NullHashEntry.push (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (pub : NullPublished flags hash key.data array fresh s t out w) :
    ∃ z, NullCommitted flags hash key.data array fresh s t out w z := by
  obtain ⟨res, supply⟩ := h.supply seq size done pub
  obtain ⟨y, stack, cont⟩ := pub.path
  have hist := h.history size done
  obtain ⟨u, read⟩ := cont.readFrom stack hist done.result supply res.1 size
  obtain ⟨dst, z, placed⟩ := read.vectorPlaceFrom cont stack hist done.result supply res size
  obtain ⟨_, mark, _⟩ := supply.2.2.2 _ _ read.1
  obtain ⟨_, path, tail⟩ := placed.1
  obtain ⟨rfl, next⟩ := VerifySequencePool.spare path mark (by decide)
  exact ⟨z, pub, ⟨u, read, placed⟩, (VerifySequencePool.unchanged tail).trans next,
    placed.vectorStoreFrom read cont stack hist supply res size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
