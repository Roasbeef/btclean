import BtcLean.Impl.ISA.LoopEngine
import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.Spend.FailedSuffix

/-!
  # The verdict on a witness program inside P2SH

  The input script is the canonical push of the redeem script, and the redeem script
  is a version-zero witness program. The output script compares the hash. This module
  compares the steps of btcd's engine with `verifyScript`. It does not depend on the
  architecture.

  Checked claims:
  * The input is valid exactly if the output script accepts the redeem script, the
    program is a true item, and the witness script leaves exactly one true item.
  * The output script and the redeem script have only opcodes that ignore the
    witness program of the engine.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script

variable {flags : Flags} {spend : SpendContext} {pk redeem program : List UInt8}
  {witness : List (List UInt8)} {ctx : Context}

/-- The canonical push of a script is a script with one push. -/
theorem push_only (small : redeem.length ≤ 520) : isPushOnly (pushEncoding redeem) = true := by
  have := isPushOnly_pushes [redeem] (by simpa using small)
  simpa using this

/-- It leaves the script on the stack. -/
theorem evalList_push (small : redeem.length ≤ 520) :
    evalList ctx [pushEncoding redeem] [] = .ok [redeem] := by
  have := run_pushEncoding_append_of_le (ctx := { ctx with script := pushEncoding redeem })
    (rest := []) (s := .initial [] 0) small rfl (by decide)
  rw [List.append_nil, Interpreter.run_nil] at this
  rw [evalList, this]
  rfl

/-- The rule for a version-zero program inside P2SH. -/
theorem nested_rule (found : witnessProgram? redeem = some (0, program))
    (lock : isPayToScriptHash pk = true) (p2sh : flags.p2sh = true)
    (active : flags.witness = true) (some : List UInt8) :
    verifyScript flags spend (pushEncoding redeem) pk witness = .ok () ↔
      Accepted (evalList ⟨flags, .base, spend.signatureChecker none none, some⟩ [pk] [redeem]) ∧
        castToBool program = true ∧ ∃ script stack, Starts program witness script stack ∧
          Clean (evalList ⟨flags, .witnessV0, spend.signatureChecker none none, some⟩ [script]
            stack) := by
  have short : redeem.length ≤ 42 := (Spend.witnessProgram_shape found).1
  have small : (pushEncoding redeem).length ≤ 10000 := by
    have := pushEncoding_length_le (show redeem.length ≤ 520 by omega)
    omega
  have size : pk.length ≤ 10000 := by
    obtain ⟨tail, rfl, size⟩ := scriptHash_head lock
    simp only [List.length_cons]
    omega
  have first := evalList_push (ctx := ⟨flags, .base, spend.signatureChecker none none, some⟩)
    (show redeem.length ≤ 520 by omega)
  have third := evalList_program (ctx := ⟨flags, .base, spend.signatureChecker none none, some⟩)
    (stack := []) found (by decide)
  rw [evalList_eval small] at first
  rw [evalList_eval (by omega)] at third
  rw [evalList_eval size]
  unfold verifyScript verifyLegacyStacks
  rw [first]
  dsimp only
  cases second : eval flags .base (spend.signatureChecker none none) 0 pk [redeem] with
  | error e => exact ⟨nofun, fun h => h.1.elim⟩
  | ok out =>
  cases out with
  | nil => exact ⟨nofun, fun h => h.1.elim⟩
  | cons top _ =>
  dsimp only [Accepted, TopTrue]
  cases yes : castToBool top with
  | false => exact ⟨nofun, fun h => absurd h.1.1 (by simp)⟩
  | true =>
  have checked := program_iff (flags := flags) (ctx := spend) (program := program)
    (witness := witness) some true
  have none := scriptHash_plain lock
  cases good : castToBool program with
  | false =>
    simp [none, active, p2sh, lock, verifyPayToScriptHash, push_only (redeem := redeem) (by omega),
      third, good, bind, Except.bind]
  | true =>
  rw [← checked]
  cases verdict : verifyWitnessProgram flags spend witness 0 program true <;>
    simp [none, active, p2sh, lock, verifyPayToScriptHash, push_only (redeem := redeem) (by omega),
      third, good, found, verdict, bind, Except.bind, Except.map]

/-- An output script for P2SH ignores the witness program of the engine. -/
theorem scriptHash_bare (lock : isPayToScriptHash pk = true) :
    ∀ t ∈ Token.readAll pk, Bare t.opcode := by
  have last : pk[22]? = Option.some 0x87 := by
    simp only [isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at lock
    exact lock.2
  obtain ⟨tail, rfl, size⟩ := scriptHash_head lock
  obtain ⟨hash, rfl, long⟩ : ∃ hash, tail = hash ++ [0x87] ∧ hash.length = 20 := by
    refine ⟨tail.take 20, ?_, by simp [size]⟩
    have := List.take_append_drop 20 tail
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ] at last
    have rest : tail.drop 20 = [0x87] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [List.getElem?_eq_getElem (by omega)] at last
      rw [Option.some.inj last]
    rw [← rest, this]
  have one : Token.read 0xa9 (0x14 :: (hash ++ [0x87])) =
      Option.some (⟨0xa9, []⟩, 0x14 :: (hash ++ [0x87])) := rfl
  have two : Token.read 0x14 (hash ++ [0x87]) = Option.some (⟨0x14, hash⟩, [0x87]) := by
    have := Interpreter.Token.read_append (extra := [0x87])
      (read_directPush (show hash.length ≤ 75 by omega))
    rw [long] at this
    exact this
  have three : Token.read 0x87 [] = Option.some (⟨0x87, []⟩, []) := rfl
  rw [Token.readAll_of_read_some one, Token.readAll_of_read_some two,
    Token.readAll_of_read_some three, Token.readAll]
  intro t mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .inr (.inr rfl)
  · exact .inl (show (0x14 : UInt8).toNat ≤ 96 by decide)
  · exact .inr (.inl rfl)

/-- A witness program with version zero ignores it too. -/
theorem program_bare (found : witnessProgram? redeem = some (0, program)) :
    ∀ t ∈ Token.readAll redeem, Bare t.opcode := by
  obtain ⟨rfl, low, high⟩ := program_shape found
  have two := read_directPush (show program.length ≤ 75 by omega)
  have one : Token.read 0 (UInt8.ofNat program.length :: program) =
      Option.some (⟨0, []⟩, UInt8.ofNat program.length :: program) := rfl
  rw [Token.readAll_of_read_some one, Token.readAll_of_read_some two, Token.readAll]
  intro t mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (by decide)
  · refine .inl ?_
    simp only [UInt8.toNat_ofNat']
    omega

end BtcLean.Impl.ISA.Loop
