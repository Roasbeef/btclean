import BtcLean.Impl.ISA.X86.VerifyUnlockHashPop

/-!
  # The x86-64 HASH160 pop and release

  The copy is no longer live when the caller's occupied end retreats.
  The two original allocations, the entire array and the separate
  digest buffer must remain live during the delete.

  Checked claims:
  * The copied slot is separate from the surviving storage.
  * The reached delete returns to +2899 with two occupied slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {u t entry pop : State} {r : Nat → Word}

variable {returned : State}

/-- The delete protects both prior payloads, the result allocation,
the entire four-slot array and the caller. -/
def survivors (signature key : List UInt8) (ptr address array : Word) : Word → Prop :=
  withRegion (withItems (withRegion live (reader 20) 20)
    [(ptr, signature), (address, key)]) array 96

/-- The computed hash survives the checked pop and the pool's
response to the sized delete of the copied key. -/
structure Dropped (signature key : List UInt8) (ptr address array fresh : Word)
    (result returned : State) : Prop where
  /-- The prior payloads are below the third payload's pool slot. -/
  earlier : Earlier live [(ptr, signature), (address, key)]
  /-- Growth reserved four vector headers. -/
  slots : array = headers 4
  /-- The temporary key copy came from the third payload slot. -/
  dup : fresh = payload 2
  /-- The allocation released is separate from everything still in use. -/
  allocation : StackCopy.DataAllocation (survivors signature key ptr address array)
    permissions fresh key.length
  /-- The checked path supplies the actual delete arguments, code and ABI. -/
  via : ∃ pop, PopCall key array fresh result pop ∧
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete pop.mem ∧
    UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size ∧
    respond pop = some returned ∧
    GetOp.Resumes (survivors signature key ptr address array) pop returned ∧
    returned.mem = pop.mem
  /-- The service returns to its pushed link. -/
  pc : returned.pc = coreAMD64EvalScriptBase + 2899
  /-- The frame pointer, locking script and stack argument are retained. -/
  saved : returned.regs 4 = sp ∧ returned.regs 5 = sp + 1840 ∧
    returned.regs 12 = result.regs 12 ∧ returned.regs 14 = sp + 1984#64 ∧
    returned.fsBase = 0x6000 ∧ returned.directionFlag = false
  /-- The handler can continue fetching checked instructions. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript returned.mem
  /-- The next operator new entry is still present. -/
  alloc : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew returned.mem
  /-- The allocator state still reflects the three prior pushes. -/
  supply : Supply returned.mem 3

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached delete passes the actual length and pointer from
the header. The allocated bytes do not overlap any surviving object. -/
theorem Writing.drop {first second : Script.Token}
    (h : Writing sig hash first.data second.data array ptr address fresh last ctor back call)
    (seq : Spend.PushSequence sig [first, second]) (size : hash.length = 20)
    (sha : RipemdAt second.data call done ripemd)
    (ripe : RipemdFinished second.data scratch ripemd fin result)
    (endAt : Hashed hash first.data second.data array ptr address fresh call result) :
    ∃ returned, Dropped first.data second.data ptr address array fresh result returned := by
  obtain ⟨slots, dup, prior⟩ := h.pool seq size
  obtain ⟨_, _, ctrl⟩ := h.control sha ripe endAt
  obtain ⟨pop, edge⟩ := endAt.pop ctrl slots dup
  have keep {a : Word} {code : Array (BitVec 8)}
      (loaded : Mapped a code call.mem) (ex : UserSpan permissions.executable a code.size) :
      Mapped a code pop.mem := by
    have protectedSpan := ex.mono fun _ h => permissions.protectedCode _ h.2
    exact Eval.preserve edge.path
      (ripe.effects.keeps.mapped protectedSpan (sha.effects.keeps.mapped protectedSpan loaded)) ex
  have ex : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  have script := Eval.preserve edge.path endAt.code endAt.exec
  have reply := deleteAt edge.pc
  have abi := VerifyWitness.resume_abi (survivors first.data second.data ptr address array) pop 0
  refine ⟨VerifyWitness.resume pop 0, prior, slots, dup, ?_,
    ⟨pop, edge, keep h.heapText.1 ex, ex, reply, abi, rfl⟩, edge.entry.2.2.2.2.1,
    ⟨?_, (abi.2.2.2.1 5 (by decide)).trans edge.regs.1,
      (abi.2.2.2.1 12 (by decide)).trans edge.regs.2.1,
      (abi.2.2.2.1 14 (by decide)).trans edge.main,
      abi.2.2.1.trans edge.regs.2.2, (VerifyWitness.resume_direction ..).1⟩,
    script,
    keep h.heapText.2 (executable (by decide) (by decide +kernel)),
    (endAt.supply.path edge.path).delete edge.pc reply⟩
  · rw [slots, dup]
    have room := (prior.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
    exact room.payloadFresh access (by simp) (seq.bounds second (by simp)).2
  rw [abi.2.1, edge.entry.1]
  rfl

/-- With the same selected unlocking pushes and locking script,
every sequence of four scratch responses reaches the deletion of
the duplicated key and the actual return link. -/
theorem dropCopy {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh _ result =>
        ∃ returned, Dropped signature.data key.data ptr address array fresh result returned) := by
  apply (hashReturned seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h sha ripe out _
  exact h.drop seq size sha ripe out

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
