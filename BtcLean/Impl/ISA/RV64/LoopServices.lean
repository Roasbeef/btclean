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
open BtcLean.Impl.ISA.RV64.Loop (LoopLibrary)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {depth fee : Nat}

private theorem outside {x : Word} : Outside [] x := fun _ h => absurd h List.not_mem_nil

/-- The model copies the open conditionals to an array that is a quarter longer. -/
theorem widens (u : Usable p A) : GrowsWords p (library own p A) A.strict := by
  have eq {s : State} {n : Nat} (call : WordsCall p A.strict n s) :
      plan A s = some (8 * (n + 1 + n / 4), ret s (A.top s.mem) (word (n + 1))
        (word (n + 1 + n / 4)) (A.take s.mem (8 * (n + 1 + n / 4))
          fun i => s.mem (s.regs 10 + word i))) := by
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
  refine ⟨fun s n call room => readyTake u (eq call) (room _ (by omega) (by omega) (by omega)),
    fun s n call room => ⟨_, planTake u (eq call) (room _ (by omega) (by omega) (by omega))⟩,
    fun s t n call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun i => s.mem (s.regs 10 + word i)
  exact ⟨rfl, rfl, rfl, rfl,
    ⟨_, rfl, ⟨by omega, by omega⟩, by omega, lined, read, write, fresh, live,
    fun i lt => bytes i (by omega), effect.grown⟩, fun x safe _ => effect.kept x safe outside⟩

/-- The model joins four strings in new memory. -/
theorem quads (u : Usable p A) : JoinsFour p (library own p A) A.strict := by
  have eq {s : State} (call : FourCall p s) :
      plan A s = some (fourSize s.regs, ret s (A.top s.mem) 0 0
        (A.take s.mem (fourSize s.regs) fun i => (joinedFour s)[i]!)) := by
    unfold plan
    dsimp only
    rw [call.1]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  refine ⟨fun s call room => readyTake u (eq call) room,
    fun s call room => ⟨_, planTake u (eq call) room⟩, fun s t call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨-, -, -, -, -, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun i => (joinedFour s)[i]!
  exact ⟨rfl, rfl, rfl, effect.grown, fun x safe _ => effect.kept x safe outside⟩

/-- One library meets all contracts of the loop. -/
theorem loop_services (u : Usable p A) (deep : 840 ≤ depth) (runs : Performs own p A.strict)
    (enough : A.strict.charge 32 ≤ fee) :
    LoopLibrary p (library own p A) A.strict depth fee where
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
  hashes := digesting u deep runs
  sha := (sha u deep runs enough).toShaCalls
  hash160 := hashes deep runs

end BtcLean.Impl.ISA.RV64.Runtime
