import BtcLean.Impl.ISA.RV64.HashLibrary
import BtcLean.Impl.ISA.RV64.LoopLibrary

/-!
  # One library meets the contracts of btcd's script loop on RV64

  The theorems about the loop assume contracts for the calls of all opcodes. If
  two of them contradicted each other, the theorems would say nothing. The model
  of the Go runtime meets all of them at once.

  Checked claims:
  * The model moves the array of the open conditionals, it joins four strings,
    and it serves the hash opcodes.
  * It meets every contract of the loop, with 32 bytes of heap for a hash.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop (LoopLibrary)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start : Memory}
  {s : State} {depth fee : Nat} {base : Word} {code : Array (BitVec 8)} {digest : List UInt8}

private theorem outside {x : Word} : Outside [] x := fun _ h => absurd h List.not_mem_nil

/-- The model copies the open conditionals to an array that is a quarter longer. -/
theorem widens (u : Usable p A) : GrowsWords p (library A) A.strict := by
  have eq {s : State} {n : Nat} (call : WordsCall p A.strict n s) :
      plan A s = (8 * (n + 1 + n / 4), ret s (A.top s.mem) (word (n + 1)) (word (n + 1 + n / 4))
        (A.take s.mem (8 * (n + 1 + n / 4)) fun i => s.mem (s.regs 10 + word i))) := by
    obtain ⟨pc, -, -, ⟨len, cap, -, small⟩, ⟨type, -⟩, -⟩ := call
    have count : (s.regs 11).toNat = n + 1 := by
      rw [len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have old : (s.regs 12).toNat = n := by
      rw [cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold plan
    dsimp only
    rw [pc]
    iterate 4 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, type, ite_eq_right (by decide), ite_eq_left rfl, count, old, len]
  refine ⟨fun s n call room => readyTake (eq call) (room _ (by omega) (by omega) (by omega)),
    fun s n call room => ⟨_, rfl, readyTake (eq call) (room _ (by omega) (by omega) (by omega))⟩,
    fun s t n call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun i => s.mem (s.regs 10 + word i)
  exact ⟨rfl, rfl, rfl, rfl,
    ⟨_, rfl, ⟨by omega, by omega⟩, by omega, lined, read, write, fresh, live,
    fun i lt => bytes i (by omega), effect.grown⟩, fun x safe _ => effect.kept x safe outside⟩

/-- The model joins four strings in new memory. -/
theorem quads (u : Usable p A) : JoinsFour p (library A) A.strict := by
  have eq {s : State} (call : FourCall p s) :
      plan A s = (fourSize s.regs, ret s (A.top s.mem) 0 0
        (A.take s.mem (fourSize s.regs) fun i => (joinedFour s)[i]!)) := by
    unfold plan
    dsimp only
    rw [call.1]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  refine ⟨fun s call room => readyTake (eq call) room,
    fun s call room => ⟨_, rfl, readyTake (eq call) room⟩, fun s t call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨-, -, -, -, -, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun i => (joinedFour s)[i]!
  exact ⟨rfl, rfl, rfl, effect.grown, fun x safe _ => effect.kept x safe outside⟩

/-- A digest in the argument slots answers the call of a hash function. -/
private theorem answers (e : GoEnter p A.strict depth 64 base code I start s)
    (eq : plan A s = (0, digested s digest)) (size : digest.length = 20) :
    Answers (library A) s fun t => Back s t ∧
      ShaReply.argument t.mem (s.regs 2 + word 8) 20 = digest ∧
      GoSpent A.strict (s.regs 2) [(s.regs 2 + word 8, 56)] fee s.mem t.mem := by
  refine answer eq free (kept_changes writeList_changes fun x mine => ?_) (digested_spec e size)
  rw [size]
  exact slots (off := 8) (k := 20) e (by decide) mine

/-- The model serves the calls of the hash opcodes. -/
theorem digesting (u : Usable p A) : HashCalls p (library A) A.strict depth fee where
  create I start d s e type _ room := by
    have eq := plan_object (A := A) (n := 32) e.pc (by rw [type]; decide)
    obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + word 8, 8)]) u room fun _ => 0
    exact answerTake eq room ⟨⟨rfl, rfl, rfl⟩, read, write, fresh, live, effect.spent⟩
  ripemd I start input s e _ _ _ _ _ arg _ := by
    refine answers e ?_ (Ripemd160.ripemd160_length input)
    unfold plan
    dsimp only
    rw [e.pc]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, arg]
    rfl
  sha1 I start input s e _ _ _ _ _ arg _ := by
    refine answers e ?_ (Sha1.sha1_length input)
    unfold plan
    dsimp only
    rw [e.pc]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, arg]
    rfl

/-- One library meets all contracts of the loop. -/
theorem loop_services (u : Usable p A) (enough : A.strict.charge 32 ≤ fee)
    (hash : Hashes160 p (library A) A.strict depth fee) :
    LoopLibrary p (library A) A.strict depth fee where
  boxes := boxes u
  two := concats u
  four := quads u
  moves := moves u
  slices := allocates u
  tables := tables u
  makes := makes u
  digest := creates u
  words := widens u
  list := grows u
  hashes := digesting u
  sha := (sha u enough).toShaCalls
  hash160 := hash

end BtcLean.Impl.ISA.RV64.Runtime
