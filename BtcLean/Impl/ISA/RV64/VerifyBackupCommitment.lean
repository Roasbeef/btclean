import BtcLean.Impl.ISA.RV64.VerifyBackupReader

/-!
  # The RV64 locking commitment on the active stack

  The third item is the published HASH160 output. The locking script
  supplies a literal of the same length, which occupies the fourth
  and last slot without changing the header allocation.

  Checked claims:
  * The linked reader uses the current cursor and both protected stacks.
  * The spare insertion reaches EvalScript +508 with private depth four.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)
open KeyHash (Stacked HandlerHistory Continued PreservesCaller)
open Eval.Payload.Sequence (during InsertHeap)
open Eval.Payload (withBuffer)
open KeyHash (Reservation Supply LiteralRead Placed)
open VerifySequencePool (index)

open Eval.Payload.Sequence (Store)

/-- The commitment and the computed digest occupy distinct, live
slots after the same linked reader and spare insertion. -/
structure Committed (flags : Flags) (hash signature key : List UInt8)
    (ptr address array fresh : Word) (s t out w z : State) : Prop where
  /-- This reader starts at the actual digest publication. -/
  published : Published flags hash signature key ptr address array fresh s t out w
  /-- The allocation, copy and depth check use that reader's return. -/
  path : ∃ u, LiteralRead ptr address array hash signature key w u lockLive ∧
    Placed ptr address array (payload 3) hash signature key u z lockLive
  /-- The allocator records four occupied payload slots. -/
  depth : index z.mem = 4
  /-- The reader and occupied vector retain separate storage. -/
  store : Store permissions lockLive z.mem (sp + 56)
    [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key), (payload 3, hash)]
    array 4 (reader 20) 20

/-- From the published digest, the checked interpreter pushes
the twenty-byte literal and passes the stack depth check. -/
theorem HashEntry.push (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w) :
    ∃ z, Committed flags hash signature.data key.data ptr address array fresh s t out w z := by
  obtain ⟨res, supply⟩ := h.supply seq size done pub
  obtain ⟨y, stack, cont⟩ := pub.path
  have hist := h.history size done
  obtain ⟨u, read⟩ := cont.readFrom stack hist done.result supply res.1 size
  obtain ⟨dst, z, placed⟩ := read.placeFrom cont stack hist done.result supply res size
  obtain ⟨_, mark, _⟩ := supply.2.2.2 _ _ read.1
  obtain ⟨_, path, tail⟩ := placed.1
  obtain ⟨rfl, next⟩ := VerifySequencePool.spare path mark (by decide)
  exact ⟨z, pub, ⟨u, read, placed⟩, (VerifySequencePool.unchanged tail).trans next,
    placed.storeFrom read cont stack hist supply res size⟩
end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
