import BtcLean.Impl.ISA.LibraryOver
import BtcLean.Impl.ISA.X86.GoServicesCalls
import BtcLean.Impl.ISA.X86.HashCalls
import BtcLean.Impl.ISA.X86.ModelRuntime

/-!
  # One library meets the contracts of the hash opcodes on x86-64

  The theorems about btcd's hash opcodes assume contracts for library calls. If
  two of them contradicted each other, the theorems would say nothing. The model
  of the Go runtime for CHECKSIG gets replies for the three hash functions
  and for arrays of 32 bytes.

  Checked claims:
  * For every usable arena, one library and one view of the heap meet all
    contracts of the five hash opcodes.
  * There are permissions and an arena of this kind.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after a hash function that returned `digest`. -/
def digested (s : State) (digest : List UInt8) : State :=
  ret s 0 0 0 (writeList s.mem (s.regs 4 + 8) digest)

/-- The replies of the hash functions and of the allocator for 32 bytes. -/
def hashReply (A : GoBump writerAssert) (s : State) : Option State :=
  let input := ShaReply.argument s.mem (s.regs 0) (s.regs 3)
  if s.pc = btcdAMD64Ripemd160Base then some (digested s (Ripemd160.ripemd160 input))
  else if s.pc = btcdAMD64Sha1SumBase then some (digested s (Sha1.sha1 input))
  else if s.pc = btcdAMD64Hash160Base then some (digested s (Hash160.hash160 input))
  else if s.pc = btcdAMD64NewObjectBase ∧ s.regs 0 = btcdAMD64Bytes32TypeBase then
    some (ret s (A.top s.mem) 0 0 (A.take s.mem 32 fun _ => 0))
  else none

/-- The model of the runtime with these replies. -/
def hashLibrary (A : GoBump writerAssert) : Library := .over (hashReply A) (library A)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start : Memory} {s : State}
  {d depth top fee : Nat} {base : Word} {code : Array (BitVec 8)} {digest : List UInt8}

/-- A call at another entry point has no new reply. -/
theorem no_reply (pc : s.pc = base) (far : base ≠ btcdAMD64Ripemd160Base ∧
    base ≠ btcdAMD64Sha1SumBase ∧ base ≠ btcdAMD64Hash160Base ∧ base ≠ btcdAMD64NewObjectBase) :
    hashReply A s = none := by
  subst pc
  unfold hashReply
  dsimp only
  rw [ite_eq_right far.1, ite_eq_right far.2.1, ite_eq_right far.2.2.1,
    ite_eq_right fun both => far.2.2.2 both.1]

/-- A call for another object has no new reply. -/
theorem no_object (pc : s.pc = btcdAMD64NewObjectBase)
    (type : s.regs 0 ≠ btcdAMD64Bytes32TypeBase) : hashReply A s = none := by
  unfold hashReply
  dsimp only
  rw [pc]
  iterate 3 rw [ite_eq_right (by decide)]
  exact ite_eq_right fun both => type both.2

/-- A digest in the argument slots is the reply of a hash function. -/
theorem digested_spec (e : GoEnter p A.heap depth top base code I start s)
    (size : digest.length = 20) {k : Nat} (wide : 20 ≤ k) (fits : 8 + k ≤ top) :
    Back s (digested s digest) ∧
      (∀ i < 20, (digested s digest).mem (s.regs 4 + 8 + word i) = (digest.getD i 0).toBitVec) ∧
      GoEffect p writerAssert A.heap (s.regs 4) [(s.regs 4 + 8, k)] fee s.mem
        (digested s digest).mem := by
  refine ⟨⟨rfl, rfl, rfl, e.run.low, e.run.high⟩, fun i lt => writeList_byte (by omega) (by omega),
    ((GoEffect.changes (writeList_changes (a := s.regs 4 + 8) (bytes := digest))
      fun x mine r one => ?_).mono fun r one => ?_).weaken (Nat.zero_le _)⟩
  · obtain rfl := List.mem_singleton.mp one
    exact e.frame.held.off_high (off := 8) (e.frame.held.records x mine)
      (by dsimp only; omega)
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- One library meets all contracts of the hash opcodes. -/
theorem hash_services (u : Usable p A) (enough : 32 ≤ fee) :
    HashCalls p (hashLibrary A) A.heap d depth fee ∧ ShaCalls p (hashLibrary A) A.heap depth fee ∧
      PayToHash.Hashes160 p (hashLibrary A) A.heap depth fee ∧
      GoType.Makes p (hashLibrary A) A.heap d ∧ Boxes p (hashLibrary A) A.heap d := by
  have old (k : Nat) := calls (I := fun _ => False) (start := fun _ => 0) (depth := k) (fee := 0)
    (shaFee := fee) (checkFee := 0) (askFee := 0) u enough
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro I start s e type _ room
    obtain ⟨lined, read, write, free, live, zero, effect⟩ := A.take_spec (C := writerAssert)
      (p := p) (m := s.mem) (n := 32) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 8)]) u.1 u.2 room
      fun _ => 0
    refine Library.over_own (t := ret s (A.top s.mem) 0 0 (A.take s.mem 32 fun _ => 0)) ?_
      ⟨⟨rfl, rfl, rfl, e.run.low, e.run.high⟩, fun _ => lined, read, write, free, live, zero,
        effect⟩
    unfold hashReply
    dsimp only
    rw [e.run.pc]
    iterate 3 rw [ite_eq_right (by decide)]
    exact ite_eq_left ⟨rfl, type⟩
  · intro I start s bytes e at3 fits _ _ stored short _
    have arg : ShaReply.argument s.mem (s.regs 0) (s.regs 3) = bytes :=
      ShaReply.reads at3 (by omega) stored
    refine Answers.run (Library.over_own (t := digested s (Ripemd160.ripemd160 bytes)) ?_
      (digested_spec e (Ripemd160.ripemd160_length _) (by decide) (by decide))) fun _ h => .done h
    unfold hashReply
    dsimp only
    rw [e.run.pc, arg, ite_eq_left rfl]
  · intro I start s bytes e at3 fits _ _ stored short _
    have arg : ShaReply.argument s.mem (s.regs 0) (s.regs 3) = bytes :=
      ShaReply.reads at3 (by omega) stored
    refine Answers.run (Library.over_own (t := digested s (Sha1.sha1 bytes)) ?_
      (digested_spec e (Sha1.sha1_length _) (by decide) (by decide))) fun _ h => .done h
    unfold hashReply
    dsimp only
    rw [e.run.pc, arg, ite_eq_right (by decide), ite_eq_left rfl]
  · intro I start msg input s e sink fits a b c clear actual
    exact Library.over_pass (no_reply e.run.pc (by decide))
      ((old depth).sha.write I start msg input s e sink fits a b c clear actual)
  · intro I start msg s e sink fits zero room
    exact Library.over_pass (no_reply e.run.pc (by decide))
      ((old depth).sha.sum I start msg s e sink fits zero room)
  · intro I start input s e fits size cap source actual
    exact Library.over_pass (no_reply e.run.pc (by decide))
      ((old depth).sha.single I start input s e fits size cap source actual)
  · intro I start s e
    exact fun a b c d => Library.over_pass (no_reply e.run.pc (by decide))
      ((old depth).sha.assertion I start s e a b c d)
  · intro I start s bytes e at3 fits legal _ stored _
    have arg : ShaReply.argument s.mem (s.regs 0) (s.regs 3) = bytes :=
      ShaReply.reads at3 (by omega) stored
    refine Library.over_own (t := digested s (Hash160.hash160 bytes)) ?_
      (digested_spec e (Hash160.hash160_length _) (by decide) (by decide))
    unfold hashReply
    dsimp only
    rw [e.run.pc, arg]
    iterate 2 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  · intro k I start s e type desc read room
    refine Library.over_pass (no_object e.run.pc ?_)
      ((old d).makes k I start s e type desc read room)
    rw [type]
    cases k <;> decide
  · intro I start code ptr len s e type desc read source err room
    exact Library.over_pass (no_reply e.run.pc (by decide))
      ((old d).boxes I start code ptr len s e type desc read source err room)

/-- There are permissions and an arena for which one library meets all contracts
of the hash opcodes. -/
theorem exists_hash_services (d depth : Nat) : ∃ (p : Permissions) (A : GoBump writerAssert),
    HashCalls p (hashLibrary A) A.heap d depth 32 ∧ ShaCalls p (hashLibrary A) A.heap depth 32 ∧
      PayToHash.Hashes160 p (hashLibrary A) A.heap depth 32 ∧
      GoType.Makes p (hashLibrary A) A.heap d ∧ Boxes p (hashLibrary A) A.heap d :=
  ⟨Model.permissions, Model.arena, hash_services Model.usable le_rfl⟩

end BtcLean.Impl.ISA.X86.Services
