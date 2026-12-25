import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.RV64.DigestRun
import BtcLean.Impl.ISA.RV64.HashRoutines
import BtcLean.Impl.ISA.RV64.HashTwice
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.NumberNip
import BtcLean.Impl.ISA.RV64.RipemdCode
import BtcLean.Impl.ISA.RV64.Sha1Code
import BtcLean.Impl.ISA.RV64.Sha256Code

/-!
  # btcd's hash opcodes on RV64

  The theorems here are about the functions for OP_RIPEMD160, OP_SHA1,
  OP_SHA256, OP_HASH160 and OP_HASH256 of the pinned btcd binary, from their
  entry to their return. The hash functions of the Go library are contracts.

  Checked claims:
  * On an empty stack such a function returns an error, as the Script rule asks.
  * Otherwise it returns nil, and the hash replaces the top item.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job Visit OnStack)
open BtcLean.Impl.ISA.RV64.Loop (Runs StackRuns opcodeArgs)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script BtcLean.Script.Interpreter

/-- The routines that every hash opcode reaches are linked, and the library
serves the conversion of errors. -/
structure HashLinks (G : Ground) (lib : Library) : Prop where
  /-- The removal of the top item. -/
  nip : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN)
  /-- The conversion of errors. -/
  box : BoxCode G lib
  /-- The allocator. -/
  object : Linked G.p G.I G.start (btcdRV64NewObjectBase, btcdRV64NewObject)
  /-- The trampoline to the allocator. -/
  jump : Linked G.p G.I G.start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)
  /-- The word of the write barrier is zero. -/
  barrier : DataAccess G.p.readable btcdRV64Barrier 4 ∧ Span G.I btcdRV64Barrier 4 ∧
    readLE G.start btcdRV64Barrier 4 = 0

/-- The code of the opcode function, the type of its array and the hash routines
that it reaches are linked. -/
def Known (j : Job) (lib : Library) (type : Word × Array (BitVec 8))
    (codes : List (Word × Array (BitVec 8))) : Prop :=
  ∀ v m, Given j v m → HashLinks (ground j v m) lib ∧ Constant j.p v.I m type ∧
    ∀ t ∈ codes, Linked j.p v.I m t

variable {j : Job} {lib : Library} {ctx : Context} {depth fee : Nat}

/-- The rule of a hash opcode only uses the main stack. -/
theorem hash_rule {hash : List UInt8 → List UInt8} (st : ExecState) :
    hashTop hash st = (hashStack hash st.stack).map fun s => { st with stack := s } := by
  unfold hashTop hashStack
  cases st.stack <;> rfl

/-- OP_RIPEMD160 only uses the main stack. -/
theorem ripemd160_stack : OnStack ctx 0xa6 fun _ => hashStack Ripemd160.ripemd160 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_SHA1 only uses the main stack. -/
theorem sha1_stack : OnStack ctx 0xa7 fun _ => hashStack Sha1.sha1 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_SHA256 only uses the main stack. -/
theorem sha256_stack : OnStack ctx 0xa8 fun _ => hashStack Sha256.sha256 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_HASH160 only uses the main stack. -/
theorem hash160_stack : OnStack ctx 0xa9 fun _ => hashStack Hash160.hash160 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_HASH256 only uses the main stack. -/
theorem hash256_stack : OnStack ctx 0xaa fun _ => hashStack Sha256.sha256d :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- The links give what the proof of an opcode function needs. -/
theorem HashLinks.needs {v : Visit} {m : Memory} {q : DigestLayout} {type entry : Word}
    {hash : List UInt8 → List UInt8} (links : HashLinks (ground j v m) lib) (given : Given j v m)
    (make : ArrayRoutine j.p lib j.H v.I m type q.wide)
    (run : HashRoutine j.p lib j.H v.I m entry q.wide depth fee hash)
    (size : ∀ bytes, (hash bytes).length = q.wide) :
    DigestNeeds (ground j v m) lib q type entry depth fee hash :=
  ⟨links.nip, nip_fails links.nip links.box given.holds.engine.write, make, run, links.barrier,
    size⟩

/-- OP_RIPEMD160 from entry to return. -/
theorem ripemd160_runs (calls : HashCalls j.p lib j.H depth fee) (make : CreatesHash j.p lib j.H)
    (known : Known j lib (btcdRV64DigestTypeBase, btcdRV64DigestType)
      [(btcdRV64OpRipemd160Base, btcdRV64OpRipemd160),
        (btcdRV64Ripemd160Base, btcdRV64Ripemd160)])
    (cost : j.H.charge 20 + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 248 ≤ j.need ∧ 112 + depth ≤ j.need) :
    Runs j lib btcdRV64OpRipemd160Base opcodeArgs 0xa6 := by
  refine (digest_run ripemd_code (fun v m given => ?_) cost box deep).runs ripemd160_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.needs given (array_twenty make links.object links.jump type)
    (ripemd_routine calls (codes _ (.tail _ (.head _)))) Ripemd160.ripemd160_length⟩

/-- OP_SHA1 from entry to return. -/
theorem sha1_runs (calls : HashCalls j.p lib j.H depth fee) (make : CreatesHash j.p lib j.H)
    (known : Known j lib (btcdRV64DigestTypeBase, btcdRV64DigestType)
      [(btcdRV64OpSha1Base, btcdRV64OpSha1), (btcdRV64Sha1SumBase, btcdRV64Sha1Sum),
        (btcdRV64Sha1SumTrampolineBase, btcdRV64Sha1SumTrampoline)])
    (cost : j.H.charge 20 + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 288 ≤ j.need ∧ 152 + depth ≤ j.need) :
    Runs j lib btcdRV64OpSha1Base opcodeArgs 0xa7 := by
  refine (digest_run sha1_code (fun v m given => ?_) cost box deep).runs sha1_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.needs given (array_twenty make links.object links.jump type)
    (sha1_routine calls (codes _ (.tail _ (.head _))) (codes _ (.tail _ (.tail _ (.head _)))))
    Sha1.sha1_length⟩

/-- OP_SHA256 from entry to return. -/
theorem sha256_runs (calls : HashCalls j.p lib j.H depth fee) (sum : ShaCalls j.p lib j.H depth fee)
    (known : Known j lib (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type)
      [(btcdRV64OpSha256Base, btcdRV64OpSha256), (btcdRV64Sha256Base, btcdRV64Sha256),
        (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline)])
    (cost : j.H.charge 32 ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 312 ≤ j.need ∧ 176 + depth ≤ j.need) :
    Runs j lib btcdRV64OpSha256Base opcodeArgs 0xa8 := by
  refine (digest_run (fee := 0) sha256_code (fun v m given => ?_) cost box deep).runs sha256_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.needs given (array_wide calls links.object links.jump type)
    (sha256_routine sum (codes _ (.tail _ (.head _))) (codes _ (.tail _ (.tail _ (.head _)))))
    Sha256.sha256_length⟩

/-- OP_HASH160 from entry to return. -/
theorem hash160_runs (calls : Hashes160 j.p lib j.H depth fee) (make : CreatesHash j.p lib j.H)
    (known : Known j lib (btcdRV64DigestTypeBase, btcdRV64DigestType)
      [(btcdRV64OpcodeHash160Base, btcdRV64OpcodeHash160),
        (btcdRV64Hash160Base, btcdRV64Hash160)])
    (cost : j.H.charge 20 + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 248 ≤ j.need ∧ 112 + depth ≤ j.need) :
    Runs j lib btcdRV64OpcodeHash160Base opcodeArgs 0xa9 := by
  refine (digest_run hash160_code (fun v m given => ?_) cost box deep).runs hash160_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.needs given (array_twenty make links.object links.jump type)
    (hash160_routine calls (codes _ (.tail _ (.head _)))) Hash160.hash160_length⟩

/-- OP_HASH256 from entry to return. -/
theorem hash256_runs (calls : HashCalls j.p lib j.H depth fee)
    (sum : ShaCalls j.p lib j.H depth fee)
    (known : Known j lib (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type)
      [(btcdRV64OpHash256Base, btcdRV64OpHash256), (btcdRV64Sha256Base, btcdRV64Sha256),
        (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline),
        (btcdRV64DoubleHashHBase, btcdRV64DoubleHashH)])
    (cost : j.H.charge 32 ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : 312 ≤ j.need ∧ 304 + depth ≤ j.need) :
    Runs j lib btcdRV64OpHash256Base opcodeArgs 0xaa := by
  refine (digest_run (depth := depth + 128) (fee := 0) hash256_code (fun v m given => ?_) cost box
    ⟨deep.1, by change 176 + _ ≤ _; omega⟩).runs hash256_stack
  obtain ⟨links, type, codes⟩ := known v m given
  exact ⟨codes _ (.head _), links.needs given (array_wide calls links.object links.jump type)
    (twice_routine (sha256_routine sum (codes _ (.tail _ (.head _)))
      (codes _ (.tail _ (.tail _ (.head _))))) (codes _ (.tail _ (.tail _ (.tail _ (.head _))))))
    Sha256.sha256d_length⟩

end BtcLean.Impl.ISA.RV64.Digest
