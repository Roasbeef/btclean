import BtcLean.Impl.ISA.LibraryOver
import BtcLean.Impl.ISA.RV64.GoRuntimeExists
import BtcLean.Impl.ISA.RV64.HashCalls
import BtcLean.Impl.ISA.ScriptStackOwned

/-!
  # One library meets the contracts of the hash opcodes on RV64

  The theorems about btcd's hash opcodes assume contracts for library calls. If
  two of them contradicted each other, the theorems would say nothing. The model
  of the Go runtime for P2SH gets replies for RIPEMD-160, SHA-1 and arrays of
  32 bytes.

  Checked claims:
  * The new replies meet the contracts of the hash opcodes, and the old replies
    keep theirs.
  * There are permissions and an arena for which one library meets all of them.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after a hash function that returned `digest`. -/
def digested (s : State) (digest : List UInt8) : State :=
  ret s 0 0 0 (writeList s.mem (s.regs 2 + word 8) digest)

/-- The replies of two hash functions and of the allocator for 32 bytes. -/
def hashReply (A : GoBump writerAssert) (s : State) : Option State :=
  let input := ShaReply.argument s.mem (s.regs 10) (s.regs 11)
  if s.pc = btcdRV64Ripemd160Base then some (digested s (Ripemd160.ripemd160 input))
  else if s.pc = btcdRV64Sha1SumBase then some (digested s (Sha1.sha1 input))
  else if s.pc = btcdRV64NewObjectBase ∧ s.regs 10 = btcdRV64Bytes32TypeBase then
    some (ret s (A.top s.mem) 0 0 (A.take s.mem 32 fun _ => 0))
  else none

/-- The model of the runtime with these replies. -/
def hashLibrary (A : GoBump writerAssert) : Library := .over (hashReply A) (library A)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start : Memory} {s : State}
  {depth fee : Nat} {base : Word} {code : Array (BitVec 8)} {digest : List UInt8}

/-- A call at another entry point has no new reply. -/
theorem no_reply (pc : s.pc = base) (far : base ≠ btcdRV64Ripemd160Base ∧
    base ≠ btcdRV64Sha1SumBase ∧ base ≠ btcdRV64NewObjectBase) : hashReply A s = none := by
  subst pc
  unfold hashReply
  dsimp only
  rw [ite_eq_right far.1, ite_eq_right far.2.1, ite_eq_right fun both => far.2.2 both.1]

/-- A call for another object has no new reply. -/
theorem no_object (pc : s.pc = btcdRV64NewObjectBase)
    (type : s.regs 10 ≠ btcdRV64Bytes32TypeBase) : hashReply A s = none := by
  unfold hashReply
  dsimp only
  rw [pc]
  iterate 2 rw [ite_eq_right (by decide)]
  exact ite_eq_right fun both => type both.2

/-- A digest in the argument slots is the reply of a hash function. -/
theorem digested_spec (e : GoEnter p A.strict depth 64 base code I start s)
    (size : digest.length = 20) :
    Back s (digested s digest) ∧
      ShaReply.argument (digested s digest).mem (s.regs 2 + word 8) 20 = digest ∧
      GoSpent A.strict (s.regs 2) [(s.regs 2 + word 8, 56)] fee s.mem (digested s digest).mem := by
  refine ⟨⟨rfl, rfl, rfl⟩, writeList_argument size (by decide),
    (((GoEffect.changes (p := p) (C := writerAssert) (writeList_changes (a := s.regs 2 + word 8)
      (bytes := digest)) fun x mine r one => ?_).mono fun r one => ?_).weaken
        (Nat.zero_le _)).spent⟩
  · obtain rfl := List.mem_singleton.mp one
    exact e.frame.held.off_high (off := 8) (e.frame.held.records x mine)
      (by dsimp only; omega)
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- One library meets all contracts of the hash opcodes if the model serves
Hash160. -/
theorem hash_services (u : Usable p A) (enough : 32 ≤ fee)
    (old : Hashes160 p (library A) A.strict depth fee) :
    HashCalls p (hashLibrary A) A.strict depth fee ∧
      ShaCalls p (hashLibrary A) A.strict depth fee ∧
      Hashes160 p (hashLibrary A) A.strict depth fee ∧ CreatesHash p (hashLibrary A) A.strict ∧
      Boxes p (hashLibrary A) A.strict := by
  let none' : Service := { depth := 0, fee := 0, image := fun _ => False, bytes := fun _ => 0 }
  have sha := (calls (S := none') (V := none') (E := none') (e' := depth) u enough
    (SigCache.checks_nil (fun _ _ _ h => h) verifies)).sha
  have boxed := boxes u
  have made := creates u
  have hash {s : State} {bytes : List UInt8} (call : Hash160Call p A.strict bytes depth s) :
      hashReply A s = none := no_reply call.pc (by decide)
  have make {s : State} (call : HashObjectCall p s) : hashReply A s = none :=
    no_object call.pc (by rw [call.type.1]; decide)
  have box {s : State} (call : BoxCall p s) : hashReply A s = none :=
    no_reply call.pc (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro I start d s e type _ room
    obtain ⟨-, read, write, free, live, -, effect⟩ := take_spec (sp := s.regs 2)
      (rs := [(s.regs 2 + word 8, 8)]) u room fun _ => 0
    refine Library.over_own (t := ret s (A.top s.mem) 0 0 (A.take s.mem 32 fun _ => 0)) ?_
      ⟨⟨rfl, rfl, rfl⟩, read, write, free, live, effect.spent⟩
    unfold hashReply
    dsimp only
    rw [e.pc]
    iterate 2 rw [ite_eq_right (by decide)]
    exact ite_eq_left ⟨rfl, type⟩
  · intro I start bytes s e _ _ _ _ _ arg _
    refine Library.over_own (t := digested s (Ripemd160.ripemd160 bytes)) ?_
      (digested_spec e (Ripemd160.ripemd160_length _))
    unfold hashReply
    dsimp only
    rw [e.pc, arg, ite_eq_left rfl]
  · intro I start bytes s e _ _ _ _ _ arg _
    refine Library.over_own (t := digested s (Sha1.sha1 bytes)) ?_
      (digested_spec e (Sha1.sha1_length _))
    unfold hashReply
    dsimp only
    rw [e.pc, arg, ite_eq_right (by decide), ite_eq_left rfl]
  · intro I start msg input s e sink fits a b c clear actual
    exact Library.over_pass (no_reply e.pc (by decide))
      (sha.write I start msg input s e sink fits a b c clear actual)
  · intro I start msg s e sink fits zero room
    exact Library.over_pass (no_reply e.pc (by decide))
      (sha.sum I start msg s e sink fits zero room)
  · intro I start input s e fits size cap source actual
    exact Library.over_pass (no_reply e.pc (by decide))
      (sha.single I start input s e fits size cap source actual)
  · intro I start s e a b c d
    exact Library.over_pass (no_reply e.pc (by decide))
      (sha.assertion I start s e a b c d)
  · exact fun bytes s call room => (Library.over_ready (hash call)).mpr
      (old.ready bytes s call room)
  · intro bytes s call room
    simpa only [hashLibrary, Library.over_reply (hash call)] using old.some bytes s call room
  · exact fun bytes s t call reply =>
      old.effect bytes s t call ((Library.over_reply (hash call)).mp reply)
  · exact fun s call room => (Library.over_ready (make call)).mpr (made.ready s call room)
  · intro s call room
    simpa only [hashLibrary, Library.over_reply (make call)] using made.some s call room
  · exact fun s t call reply =>
      made.effect s t call ((Library.over_reply (make call)).mp reply)
  · exact fun s call high room => (Library.over_ready (box call)).mpr
      (boxed.ready s call high room)
  · intro s call high room
    simpa only [hashLibrary, Library.over_reply (box call)] using boxed.some s call high room
  · exact fun s t call high reply =>
      boxed.effect s t call high ((Library.over_reply (box call)).mp reply)

/-- There are permissions and an arena for which one library meets all contracts
of the hash opcodes. -/
theorem exists_hash_services (depth : Nat) : ∃ (p : Permissions) (A : GoBump writerAssert),
    HashCalls p (hashLibrary A) A.strict depth 32 ∧ ShaCalls p (hashLibrary A) A.strict depth 32 ∧
      Hashes160 p (hashLibrary A) A.strict depth 32 ∧ CreatesHash p (hashLibrary A) A.strict ∧
      Boxes p (hashLibrary A) A.strict := by
  let none' : Service := { depth := 0, fee := 0, image := fun _ => False, bytes := fun _ => 0 }
  refine ⟨access, arena, hash_services usable le_rfl ?_⟩
  have texts : ∀ t ∈ Digest.codeParts, t.1.toNat % 2 = 0 ∧ t.1.toNat + t.2.size ≤ 0xa00000 := by
    decide +kernel
  refine (services (S := Digest.linked arena.strict (fun _ => 0) depth 32) (V := none')
    (E := none') (e := depth) (e' := depth) (k := 0) usable (by decide)
    (Digest.linked_covers fun t mem => ?_) le_rfl
    (SigCache.checks_nil (fun _ _ _ h => h) verifies)).left.hash
  obtain ⟨even, fits⟩ := texts t mem
  refine ⟨even, by omega, fun i hi => ?_⟩
  change (t.1 + BitVec.ofNat 64 i).toNat < 0xa00000
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Runtime
