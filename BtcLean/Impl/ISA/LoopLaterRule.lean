import BtcLean.Impl.ISA.LoopNestedRule

/-!
  # A witness program with a later version

  A witness program with a version other than zero starts no script, except for Taproot.
  Then the input is valid if the program is a true item. This module does not depend on the
  architecture.

  Checked claims:
  * The script that leaves such a program puts the version and the program on the stack.
  * The rule for these programs, as an output script and inside P2SH.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Interpreter (run)

variable {ctx : Context} {pk program redeem : List UInt8} {stack witness : List (List UInt8)}
  {n : Nat} {flags : Flags} {spend : SpendContext}

/-- The two opcodes of the script. -/
theorem later_shape (found : witnessProgram? pk = some (n, program)) (later : n ≠ 0) :
    pk = UInt8.ofNat (0x50 + n) :: UInt8.ofNat program.length :: program ∧ n ≤ 16 ∧
      2 ≤ program.length ∧ program.length ≤ 40 := by
  match pk with
  | [] | [_] => cases found
  | op :: size :: tail =>
    simp only [witnessProgram?] at found
    split at found
    · rename_i valid
      obtain ⟨low, high, which, eq⟩ := valid
      simp only [List.length_cons] at low high eq
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨version, rfl⟩ := found
      have some_ : op ≠ 0 := by
        rintro rfl
        exact later (version.symm.trans (ite_eq_left rfl))
      rw [ite_eq_right some_] at version
      have range := which.resolve_left some_
      refine ⟨?_, by omega, by omega, by omega⟩
      have one : UInt8.ofNat (0x50 + n) = op := by
        rw [← show op.toNat = 0x50 + n by omega]
        exact UInt8.ofNat_toNat
      have two : UInt8.ofNat tail.length = size := by
        rw [← show size.toNat = tail.length by omega]
        exact UInt8.ofNat_toNat
      rw [one, two]
    · cases found

/-- The opcodes from OP_1 to OP_16 push one byte. -/
theorem step_version {ctx : Context} {k : Nat} {s : ExecState} (some_ : n ≠ 0) (small : n ≤ 16)
    (open_ : s.conditions = []) (room : s.stack.length + s.altStack.length < 1000) :
    Interpreter.step ctx ⟨UInt8.ofNat (0x50 + n), []⟩ k s =
      .ok { s with
        stack := [UInt8.ofNat n] :: s.stack
        opcodePosition := s.opcodePosition + 1 } := by
  have value : (UInt8.ofNat (0x50 + n)).toNat = 0x50 + n := by simp; omega
  have kind : Opcode.ofByte (UInt8.ofNat (0x50 + n)) = .pushNumber n := by
    unfold Opcode.ofByte
    dsimp only
    rw [value, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 1
    omega
  have codes : ∀ k : Nat, k ≤ 16 → k ≠ 0 → ScriptNum.encode (k : Int) = [UInt8.ofNat k] := by
    decide +kernel
  have count : Interpreter.countOpcode ctx (UInt8.ofNat (0x50 + n)) s = .ok s := by
    unfold Interpreter.countOpcode
    rw [value]
    simp [show ¬0x60 < 0x50 + n by omega]
  have fits : ¬1000 < s.stack.length + 1 + s.altStack.length := by omega
  generalize UInt8.ofNat (0x50 + n) = op at kind count ⊢
  simp [Interpreter.step, Interpreter.dispatch, count, kind, Opcode.isDisabled, open_,
    Interpreter.execute, Interpreter.push, bind, Except.bind, Interpreter.checkStackSize, fits,
    codes n small some_]

/-- These opcodes have no operand. -/
theorem read_version {tail : List UInt8} (small : n ≤ 16) :
    Token.read (UInt8.ofNat (0x50 + n)) tail = some (⟨UInt8.ofNat (0x50 + n), []⟩, tail) := by
  refine Interpreter.Token.read_of_lt ?_ tail
  simp only [UInt8.toNat_ofNat']
  omega

/-- The script leaves the program on top of its version. -/
theorem evalList_later (found : witnessProgram? pk = some (n, program)) (later : n ≠ 0)
    (few : stack.length < 999) :
    evalList ctx [pk] stack = .ok (program :: [UInt8.ofNat n] :: stack) := by
  obtain ⟨rfl, small, low, high⟩ := later_shape found later
  have hpush := read_directPush (show program.length ≤ 75 by omega)
  have hsize : (UInt8.ofNat program.length).toNat = program.length := by simp; omega
  have hread := read_version (n := n) (tail := UInt8.ofNat program.length :: program) small
  rw [evalList, Interpreter.run_cons_of_read _ hread,
    step_version later small rfl (by simp [ExecState.initial]; omega)]
  dsimp only
  rw [Interpreter.run_cons_of_read _ hpush,
    Interpreter.step_push (by simp only; omega) (by simp only; omega) rfl
      (by simp [ExecState.initial]; omega)]
  simp [Interpreter.run_nil, ExecState.initial, evalList]

/-- Such a script ignores the witness program of the engine. -/
theorem later_bare (found : witnessProgram? pk = some (n, program)) (later : n ≠ 0) :
    ∀ t ∈ Token.readAll pk, Bare t.opcode := by
  obtain ⟨rfl, small, low, high⟩ := later_shape found later
  have two := read_directPush (show program.length ≤ 75 by omega)
  rw [Token.readAll_of_read_some (read_version small), Token.readAll_of_read_some two,
    Token.readAll]
  intro t mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
  · refine .inl ?_
    simp only [UInt8.toNat_ofNat']
    omega

/-- btcd can parse such a script. -/
theorem later_parses (found : witnessProgram? pk = some (n, program)) (later : n ≠ 0) :
    Spend.Parses pk := by
  obtain ⟨rfl, small, low, high⟩ := later_shape found later
  have two := read_directPush (show program.length ≤ 75 by omega)
  exact (Spend.parses_cons _ _).mpr ⟨_, _, read_version small,
    (Spend.parses_cons _ _).mpr ⟨_, _, two, Spend.parses_nil⟩⟩

/-- The push of a redeem script ignores the witness program of the engine too. -/
theorem push_bare (small : redeem.length ≤ 520) :
    ∀ t ∈ Token.readAll (pushEncoding redeem), Bare t.opcode := by
  obtain ⟨op, tail, eq, low, read⟩ := read_pushEncoding small
  rw [eq, Token.readAll_of_read_some read, Token.readAll]
  intro t mem
  obtain rfl := List.mem_singleton.mp mem
  exact .inl (by dsimp only; omega)

/-- The program starts no script: the version is not zero, and it is no Taproot spend. -/
def Unstarted (flags : Flags) (n : Nat) (program : List UInt8) (nested : Bool) : Prop :=
  n ≠ 0 ∧ (n = 1 → program.length = 32 → nested = false → flags.taproot = false)

/-- The rule accepts each program that starts no script. -/
theorem Unstarted.accepts {nested : Bool} (h : Unstarted flags n program nested) :
    verifyWitnessProgram flags spend witness n program nested = .ok () := by
  unfold verifyWitnessProgram
  rw [ite_eq_right h.1]
  split
  · rename_i taproot
    rw [h.2 taproot.1 taproot.2.1 taproot.2.2]
    rfl
  · rfl

/-- The rule for an output with such a program and an empty input script. -/
theorem later_native_rule (found : witnessProgram? pk = some (n, program))
    (h : Unstarted flags n program false) (active : flags.witness = true) :
    verifyScript flags spend [] pk witness = .ok () ↔ castToBool program = true := by
  have size : pk.length ≤ 10000 := (Spend.witnessProgram_shape found).1.trans (by decide)
  have left := evalList_later (ctx := ⟨flags, .base, spend.signatureChecker none none, pk⟩)
    (stack := []) found h.1 (by decide)
  rw [evalList_eval size] at left
  rw [Spend.verifyScript_nativeProgram found left, ite_eq_left active, h.accepts]
  cases castToBool program <;> simp

/-- The rule for such a program inside P2SH. -/
theorem later_nested_rule (found : witnessProgram? redeem = some (n, program))
    (h : Unstarted flags n program true) (lock : isPayToScriptHash pk = true)
    (p2sh : flags.p2sh = true) (active : flags.witness = true) (some : List UInt8) :
    verifyScript flags spend (pushEncoding redeem) pk witness = .ok () ↔
      Accepted (evalList ⟨flags, .base, spend.signatureChecker none none, some⟩ [pk] [redeem]) ∧
        castToBool program = true := by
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
  have third := evalList_later (ctx := ⟨flags, .base, spend.signatureChecker none none, some⟩)
    (stack := []) found h.1 (by decide)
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
  have none := scriptHash_plain lock
  have verdict := h.accepts (spend := spend) (witness := witness)
  cases good : castToBool program <;>
    simp [none, active, p2sh, lock, verifyPayToScriptHash, push_only (redeem := redeem) (by omega),
      third, good, found, verdict, bind, Except.bind, Except.map]

/-- The consensus rule for one input, as a rule on its scripts. -/
theorem scriptCheck_iff {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    {index : Nat} {first second : List UInt8} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[index]? = some input) (spent : coins[index]? = some coin)
    (sig : first = input.scriptSig.code.val) (pk : second = coin.output.scriptPubKey.code.val) :
    scriptCheck flags coins index tx = true ↔
      verifyScript flags ⟨coins.map Coin.output, index, tx⟩ first second
        (tx.inputWitness index) = .ok () := by
  rw [scriptCheck_eq _ ordered selected spent, ← sig, ← pk]
  cases verifyScript flags ⟨coins.map Coin.output, index, tx⟩ first second
    (tx.inputWitness index) with
  | error e => simp [spendVerdict]
  | ok u => simp [spendVerdict]

end BtcLean.Impl.ISA.Loop
