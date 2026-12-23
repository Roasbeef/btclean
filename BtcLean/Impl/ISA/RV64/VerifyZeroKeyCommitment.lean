import BtcLean.Impl.ISA.RV64.VerifyBackupCommitment
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyReader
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
variable {sig : List UInt8} {flags : Flags} {signature : Script.Token}
open SequencePool (headers reader payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u w : State}
variable {z y out : State}
open KeyHash (LiteralRead Placed)
open VerifySequencePool (index)

/-- The commitment and the computed digest occupy distinct, live
slots after the same linked reader and spare insertion. -/
structure ZeroKeyCommitted (flags : Flags) (hash bytes : List UInt8)
    (s t out w z : State) : Prop where
  /-- This reader starts at the actual digest publication. -/
  published : ZeroKeyPublished flags hash bytes s t out w
  /-- The allocation, copy and depth check use that reader's return. -/
  path : ∃ u, LiteralRead (firstPtr bytes) 0 (headers 4) hash bytes [] w u lockLive ∧
    Placed (firstPtr bytes) 0 (headers 4) (payload 3) hash bytes [] u z lockLive
  /-- The allocator records four occupied slots. -/
  depth : index z.mem = 4
  /-- The reader and occupied vector retain separate storage. -/
  store : Eval.Payload.Initial.Slots permissions lockLive z.mem (sp + 56)
    [(firstPtr bytes, bytes), (0, []), (payload 2, Hash160.hash160 []), (payload 3, hash)]
    (headers 4) 4 (reader 20) 20

/-- From the published digest, the checked interpreter pushes
the twenty-byte literal and passes the stack depth check. -/
theorem ZeroKeyHashEntry.push (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out)
    (pub : ZeroKeyPublished flags hash signature.data s t out w) :
    ∃ z, ZeroKeyCommitted flags hash signature.data s t out w z := by
  obtain ⟨res, supply⟩ := h.supply seq size done pub
  obtain ⟨y, stack, cont⟩ := pub.path
  have hist := h.history size done
  obtain ⟨u, read⟩ := cont.readEmptyFrom stack hist done.result supply res.1 size
  obtain ⟨dst, z, placed⟩ := read.emptyPlaceFrom cont stack hist done.result supply res size
  obtain ⟨_, mark, _⟩ := supply.2.2.2 _ _ read.1
  obtain ⟨_, path, tail⟩ := placed.1
  obtain ⟨rfl, next⟩ := VerifySequencePool.spare path mark (by decide)
  exact ⟨z, pub, ⟨u, read, placed⟩, (VerifySequencePool.unchanged tail).trans next,
    placed.emptyStoreFrom read cont stack hist supply res size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
