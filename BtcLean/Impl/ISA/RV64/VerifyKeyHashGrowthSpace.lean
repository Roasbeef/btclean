import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthRequest

/-!
  # Fresh signature storage at the actual RV64 call

  The concrete push history still locates every live allocation.
  Use the same retained regions as the hash and comparison paths.

  Checked claims:
  * The reader, object array and original payloads all precede the buffer.
  * The actual caller therefore supplies the freshness proof for growth.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (headers signatureBuffer reader)
open VerifySequenceFixture (bounded live)
open Eval.Payload.Sequence (Store protect)
open VerifyWitness (sp)

variable {sig : List UInt8} {fresh : Word}

/-- The stack, its backing array, its two items and its reader are all
below the dedicated storage for the first signature push. -/
def BeforeBuffer [room : StackRoom (BitVec 64)] (ptr address array : Word)
    (signature key : List UInt8) : Prop :=
  ∀ x, retained ptr address array signature key x → x.toNat < signatureBuffer.toNat

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two-item handler history places the live objects below the
buffer used for an external signature. That holds for either P2SH choice. -/
theorem HandlerHistory.beforeBuffer
    (origin : HandlerHistory sig hash signature key ptr address array fresh s)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    BeforeBuffer ptr address array signature key := by
  have arr := (origin.reuse sa kb).1
  obtain ⟨_, _, _, _, earlier, _⟩ := origin
  have early := earlier sa kb
  rw [arr]
  have held := (early.reserve (by decide : 20 ≤ 520)).array (by decide : 4 ≤ 2000)
  intro x hx
  have below := held x hx
  change x.toNat < 0x4000000 + 1024 * 2 ∨
    0x4200000 ≤ x.toNat ∧ x.toNat < 0x4500000 at below
  change x.toNat < 0x4600000
  omega

/-- The earlier push history places both payloads in the first pool.
The reader and the grown stack array occupy their own lower slots. -/
theorem FromHandler.beforeBuffer
    (origin : FromHandler sig hash signature key ptr address array fresh s)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    BeforeBuffer ptr address array signature key := by
  exact origin.history.beforeBuffer sa kb

/-- The original CHECKSIG history also supplies the placement of
live objects, so a continuation can justify a new allocation. -/
theorem CheckSigThrough.withSpace {P Q : Word → Word → Word → State → Prop}
    (h : CheckSigThrough sig hash signature key P)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (step : ∀ {ptr address array z}, BeforeBuffer ptr address array signature key →
      P ptr address array z → Q ptr address array z) :
    CheckSigThrough sig hash signature key Q := by
  apply OperandsThrough.extend h
  rintro ptr address array fresh out z call w s _ origin _ _ _ _ _
    ⟨t, v, a, test, pass, path, atA, q⟩
  exact ⟨t, v, a, test, pass, path, atA, step (origin.beforeBuffer sa kb) q⟩

omit supplied in
/-- The growth request reserves fresh, non-wrapping, readable and
writable storage outside every live byte of the actual caller. -/
theorem BeforeBuffer.allocate [room : StackRoom (BitVec 64)]
    (h : BeforeBuffer ptr address array signature key)
    (large : 28 < n) (small : n ≤ 523) :
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer (Spend.signatureCapacity n) :=
  Core.SequencePool.signatureFresh VerifySequencePool.access large small h

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
