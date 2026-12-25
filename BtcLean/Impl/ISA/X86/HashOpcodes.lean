import BtcLean.Impl.ISA.X86.DigestRun
import BtcLean.Impl.ISA.X86.HashCalls
import BtcLean.Impl.ISA.X86.HashTwice
import BtcLean.Impl.ISA.X86.RipemdCode
import BtcLean.Impl.ISA.X86.Sha1Code
import BtcLean.Impl.ISA.X86.Sha256Code

/-!
  # btcd's hash opcodes on x86-64

  The theorems here are about the functions for OP_RIPEMD160, OP_SHA1,
  OP_SHA256, OP_HASH160 and OP_HASH256 of the pinned btcd binary, from their
  entry to their return. The hash functions of the Go library are contracts.

  Checked claims:
  * On an empty stack such a function returns an error, as the Script rule asks.
  * Otherwise it returns nil, and the hash replaces the top item.
-/

namespace BtcLean.Impl.ISA.X86.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Loop

/-- The routines that every hash opcode reaches are linked, and the library
serves the conversion of errors. -/
structure HashLinks (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The removal of the top item. -/
  stack : StackNeeds p lib H d I start
  /-- The allocator. -/
  object : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- The word of the write barrier is zero. -/
  quiet : Quiet p I start

/-- The code of the opcode function, the type of its array and the hash routines
that it reaches are linked. -/
def Known (j : Job) (lib : Library) (d : Nat) (type : Word × Array (BitVec 8))
    (codes : List (Word × Array (BitVec 8))) : Prop :=
  ∀ v m, Given j v m → HashLinks j.p lib j.H d v.I m ∧ Constant j.p v.I m type ∧
    ∀ t ∈ codes, Linked j.p v.I m t

variable {j : Job} {lib : Library} {d depth fee : Nat}

/-- OP_RIPEMD160 from entry to return. -/
theorem ripemd160_runs (calls : HashCalls j.p lib j.H d depth fee)
    (makes : GoType.Makes j.p lib j.H d)
    (known : Known j lib d (btcdAMD64DigestTypeBase, btcdAMD64DigestType)
      [(btcdAMD64OpRipemd160Base, btcdAMD64OpRipemd160),
        (btcdAMD64Ripemd160Base, btcdAMD64Ripemd160)])
    (cost : j.H.charge 20 + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 320 ≤ j.need ∧ 256 + d ≤ j.need ∧ 112 + depth ≤ j.need) :
    Handles j lib btcdAMD64OpRipemd160Base opcodeArgs 0xa6 := by
  refine (digest_run (type := (btcdAMD64DigestTypeBase, btcdAMD64DigestType))
    (callee := (btcdAMD64Ripemd160Base, btcdAMD64Ripemd160))
    (fun _ _ text user => ripemd_code text user) (.inl rfl) (fun v m given => ?_)
    Ripemd160.ripemd160_length (by decide) cost box deep).runs ripemd160_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.stack, links.object, makes.array .twenty, type,
    calls.ripemd _ _, codes _ (.tail _ (.head _)), links.quiet⟩

/-- OP_SHA1 from entry to return. -/
theorem sha1_runs (calls : HashCalls j.p lib j.H d depth fee) (makes : GoType.Makes j.p lib j.H d)
    (known : Known j lib d (btcdAMD64DigestTypeBase, btcdAMD64DigestType)
      [(btcdAMD64OpSha1Base, btcdAMD64OpSha1), (btcdAMD64Sha1SumBase, btcdAMD64Sha1Sum)])
    (cost : j.H.charge 20 + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 360 ≤ j.need ∧ 296 + d ≤ j.need ∧ 152 + depth ≤ j.need) :
    Handles j lib btcdAMD64OpSha1Base opcodeArgs 0xa7 := by
  refine (digest_run (type := (btcdAMD64DigestTypeBase, btcdAMD64DigestType))
    (callee := (btcdAMD64Sha1SumBase, btcdAMD64Sha1Sum)) (fun _ _ text user => sha1_code text user)
    (.inr (.inl rfl)) (fun v m given => ?_) Sha1.sha1_length (by decide) cost box deep).runs
    sha1_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.stack, links.object, makes.array .twenty, type,
    calls.sha1 _ _, codes _ (.tail _ (.head _)), links.quiet⟩

/-- OP_SHA256 from entry to return. -/
theorem sha256_runs (calls : HashCalls j.p lib j.H d depth fee)
    (sum : ShaCalls j.p lib j.H depth fee)
    (known : Known j lib d (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type)
      [(btcdAMD64OpSha256Base, btcdAMD64OpSha256), (btcdAMD64Sha256Base, btcdAMD64Sha256)])
    (cost : j.H.charge 32 ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 384 ≤ j.need ∧ 320 + d ≤ j.need ∧ 176 + depth ≤ j.need) :
    Handles j lib btcdAMD64OpSha256Base opcodeArgs 0xa8 := by
  refine (digest_run (type := (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type))
    (callee := (btcdAMD64Sha256Base, btcdAMD64Sha256)) (fee := 0)
    (fun _ _ text user => sha256_code text user) (.inr (.inr rfl)) (fun v m given => ?_)
    Sha256.sha256_length (by decide) cost box deep).runs sha256_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.stack, links.object, calls.create, type, sum.routine,
    codes _ (.tail _ (.head _)), links.quiet⟩

/-- OP_HASH160 from entry to return. -/
theorem hash160_runs (calls : PayToHash.Hashes160 j.p lib j.H depth fee)
    (makes : GoType.Makes j.p lib j.H d)
    (known : Known j lib d (btcdAMD64DigestTypeBase, btcdAMD64DigestType)
      [(btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160),
        (btcdAMD64Hash160Base, btcdAMD64Hash160)])
    (cost : j.H.charge 20 + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 320 ≤ j.need ∧ 256 + d ≤ j.need ∧ 112 + depth ≤ j.need) :
    Handles j lib btcdAMD64OpcodeHash160Base opcodeArgs 0xa9 := by
  refine (digest_run (type := (btcdAMD64DigestTypeBase, btcdAMD64DigestType))
    (callee := (btcdAMD64Hash160Base, btcdAMD64Hash160))
    (fun _ _ text user => hash160_code text user) (.inl rfl) (fun v m given => ?_)
    Hash160.hash160_length (by decide) cost box deep).runs hash160_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.stack, links.object, makes.array .twenty, type, calls.routine,
    codes _ (.tail _ (.head _)), links.quiet⟩

/-- OP_HASH256 from entry to return. -/
theorem hash256_runs (user : Canonical j.p) (calls : HashCalls j.p lib j.H d depth fee)
    (sum : ShaCalls j.p lib j.H depth fee)
    (known : Known j lib d (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type)
      [(btcdAMD64OpHash256Base, btcdAMD64OpHash256),
        (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH), (btcdAMD64Sha256Base, btcdAMD64Sha256)])
    (cost : j.H.charge 32 ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 384 ≤ j.need ∧ 320 + d ≤ j.need ∧ 312 + depth ≤ j.need) :
    Handles j lib btcdAMD64OpHash256Base opcodeArgs 0xaa := by
  refine (digest_run (type := (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type))
    (callee := (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH)) (depth := depth + 136)
    (fee := 0) (fun _ _ text user => hash256_code text user) (.inr (.inr rfl))
    (fun v m given => ?_) Sha256.sha256d_length (by decide) cost box
    ⟨deep.1, deep.2.1, by omega⟩).runs hash256_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.stack, links.object, calls.create, type,
    twice_routine user (fun _ _ => sum.routine) (codes _ (.tail _ (.tail _ (.head _))))
      (codes _ (.tail _ (.head _))), codes _ (.tail _ (.head _)), links.quiet⟩

end BtcLean.Impl.ISA.X86.Digest
