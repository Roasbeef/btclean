import BtcLean.Impl.ISA.LoopNestedProgram
import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.X86.ModelWired

/-!
  # The engine of the example for a witness program inside P2SH on x86-64

  The input script is the push of the redeem script. It starts with the length of the redeem
  script, and the witness program follows two bytes later. The engine refers to these bytes.

  Checked claims:
  * The input script has the three bytes in front of the witness program.
  * The engine refers to the bytes of the witness program in the input script.
  * Its words describe the start of the input script.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room things)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (pushEncoding witnessProgram?)
open BtcLean.Serialize

/-- The word `k` of the engine and of the list of scripts behind it. The input script has `left`
bytes, and its witness program starts with the fourth one. The output script has `right`
bytes. -/
def nestedWord (base : Memory) (flags : Script.Flags) (index left right : Nat) (amount : Word)
    (k : Nat) : Word :=
  if k = 12 then WitnessFixture.cache ledge
  else if k = 49 then 0xc003
  else if k = 50 ∨ k = 51 then word (left - 3)
  else if k = 52 then amount
  else engineWord true base flags index left right k

/-- The memory at the entry of Execute. -/
def nestedBoard (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (items : List (List UInt8)) (flags : Script.Flags) (amount : Word) : Memory :=
  ground (nestedWord (laden body i input pk items sig) flags i sig.length pk.length amount)
    (laden body i input pk items sig)

variable {body : TxBody} {i left right : Nat} {input : TxIn} {redeem pk program : List UInt8}
  {items : List (List UInt8)} {amount : Word} {flags : Script.Flags} {w : Turn} {base : Memory}

/-- The input script starts with three bytes, and the program follows. -/
theorem push_shape (found : witnessProgram? redeem = some (0, program)) :
    pushEncoding redeem =
      UInt8.ofNat redeem.length :: 0 :: UInt8.ofNat program.length :: program := by
  obtain ⟨shape, -, high⟩ := program_shape found
  have long : redeem.length = program.length + 2 := by rw [shape]; rfl
  rw [pushEncoding, ite_eq_left (by omega : redeem.length < 0x4c)]
  exact congrArg _ shape

/-- The words of the engine have the common form. The P2SH rule is active. -/
theorem nested_wired :
    Wired (nestedWord base flags i left right amount) base i left right true amount where
  head k lt := by
    rw [nestedWord, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), engineWord, ite_eq_right (by omega), ite_eq_left (by omega),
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
theorem nested_program {j : Job} (l : Fits body i input (pushEncoding redeem) pk)
    (r : Room ledge items) (many : items.length ≤ 1000) (few : items.flatten.length ≤ 2 ^ 40)
    (found : witnessProgram? redeem = some (0, program)) (perms : j.p = permissions)
    (place : j.pl = sceneAt 0 0xc000 (pushEncoding redeem).length) (I : w.I = granted) :
    ProgramAt j w i 0xc003 program ledge (things ledge items items.length) items.length 2
      (nestedBoard body i input (pushEncoding redeem) pk items flags amount) := by
  have shape := push_shape found
  obtain ⟨-, -, high⟩ := program_shape found
  generalize pushEncoding redeem = sig at *
  have long : sig.length = program.length + 3 := by rw [shape]; rfl
  have e := nested_wired (base := laden body i input pk items sig) (flags := flags) (i := i)
    (left := sig.length) (right := pk.length) (amount := amount)
  have code := (e.filed l r 0 (by decide)).code
  change Span _ 0xc000 sig.length ∧ ∀ k (h : k < sig.length),
    nestedBoard body i input sig pk items flags amount (0xc000 + word k) = sig[k].toBitVec
    at code
  refine e.engine ⟨rfl, rfl, congrArg word (by omega)⟩
    (e.witness l r many few (by decide) (by omega) ?_) perms place I
  refine ⟨code.1.field 3 program.length (by omega), fun j lt => ?_⟩
  have := code.2 (3 + j) (by omega)
  rw [show (0xc000 : Word) + word (3 + j) = 0xc003 + word j by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl] at this
  refine this.trans (congrArg UInt8.toBitVec ?_)
  simp only [shape, Nat.add_comm 3 j, List.getElem_cons_succ]

/-- The words of the engine at the start of the input script. -/
theorem nested_dawning :
    Dawning (nestedWord base flags i left right amount) flags 0 0xc000 left where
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
