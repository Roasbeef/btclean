import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.X86.ModelWired

/-!
  # The engine of the example for a native witness program on x86-64

  Checked claims:
  * The engine refers to the bytes of the witness program in the output script.
  * Its words describe the start of the output script.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room things)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (witnessProgram?)
open BtcLean.Serialize

variable {body : TxBody} {i n : Nat} {input : TxIn} {pk program : List UInt8}
  {items : List (List UInt8)} {amount : Word} {flags : Script.Flags} {w : Turn} {base : Memory}

/-- The words of the engine have the common form. The P2SH rule is not active, and the input
script is empty. -/
theorem native_wired : Wired (nativeWord base flags i n amount) base i 0 n false amount where
  head k lt := by rw [nativeWord, ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel]
  index := rfl
  mark := rfl
  cache := rfl
  hashes := rfl
  room := rfl
  amount := rfl
  first := ⟨rfl, rfl, rfl⟩
  second := ⟨rfl, rfl, rfl⟩

/-- The engine holds a version-zero program, and its list of two scripts is full. -/
theorem native_program {j : Job} (l : Fits body i input [] pk) (r : Room ledge items)
    (many : items.length ≤ 1000) (few : items.flatten.length ≤ 2 ^ 40)
    (found : witnessProgram? pk = some (0, program)) (perms : j.p = permissions)
    (place : j.pl = sceneAt 1 0x9000 pk.length) (I : w.I = granted) :
    ProgramAt j w i 0x9002 program ledge (things ledge items items.length) items.length 2
      (nativeBoard body i input pk items flags amount) := by
  obtain ⟨shape, -, high⟩ := program_shape found
  have long : pk.length = program.length + 2 := by rw [shape]; rfl
  have e := native_wired (base := laden body i input pk items) (flags := flags) (i := i)
    (n := pk.length) (amount := amount)
  have code := (e.filed (sig := []) l r 1 (by decide)).code
  change Span _ 0x9000 pk.length ∧ ∀ k (h : k < pk.length),
    nativeBoard body i input pk items flags amount (0x9000 + word k) = pk[k].toBitVec at code
  refine e.engine (sig := []) ⟨rfl, rfl, congrArg word (by omega)⟩
    (e.witness (sig := []) l r many few (by decide) (by omega) ?_) perms place I
  refine ⟨code.1.field 2 program.length (by omega), fun j lt => ?_⟩
  have := code.2 (2 + j) (by omega)
  rw [show (0x9000 : Word) + word (2 + j) = 0x9002 + word j by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl] at this
  refine this.trans (congrArg UInt8.toBitVec ?_)
  simp only [shape, Nat.add_comm 2 j, List.getElem_cons_succ]

/-- The words of the engine at the start of the output script. -/
theorem native_dawning : Dawning (nativeWord base flags i n amount) flags 1 0x9000 n where
  flags := rfl
  scripts := ⟨rfl, rfl⟩
  index := ⟨rfl, by decide⟩
  token := ⟨rfl, rfl, rfl⟩
  position := rfl
  main := ⟨rfl, rfl⟩
  alt := ⟨rfl, rfl⟩
  zero := by
    simp only [blanks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Model
