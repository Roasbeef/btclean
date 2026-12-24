import BtcLean.Impl.ISA.Spend.FailedSuffix
import BtcLean.Impl.ISA.Spend.MultisigAnswer

/-!
  # Running an m-of-n script

  The script pushes the signature count, the keys and the key count, then
  runs OP_CHECKMULTISIG. The counts may be small-integer opcodes or data
  pushes of a script number, so zero signatures and 17 to 20 keys are
  included. The keys may have any length up to 520 and any push opcode.

  Checked claims:
  * The script answers its signatures and the extra item below them, for
    base and witness v0, with other items below the operands.
  * It is never a witness program or P2SH.
  * The canonical script for 1 to 16 keys has this shape.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {ctx : SpendContext} {version : SigVersion} {n m : Nat}
  {script bytes dummy : List UInt8} {token : Token} {tokens more keys : List Token}
  {sigs : List (List UInt8)}

/-- The token pushes the number `n`: one of OP_1 to OP_16, or a data push
that reads as `n`. -/
def CountToken (token : Token) (n : Nat) : Prop :=
  (token.data = [] ∧ token.opcode.toNat = 0x50 + n ∧ 1 ≤ n ∧ n ≤ 16) ∨
    (token.opcode.toNat ≤ 78 ∧ readNumber token.data = .ok n)

/-- The script pushes `m`, the keys and the number of keys, and ends with
OP_CHECKMULTISIG. There are at most 20 keys, at least `m`, and the script
fits the 10,000-byte limit. -/
def MultisigScript (script : List UInt8) (m : Nat) (keys : List Token) : Prop :=
  ∃ required total : Token, Parses script ∧
    Token.readAll script = required :: (keys ++ [total, ⟨0xae, []⟩]) ∧
    CountToken required m ∧ CountToken total keys.length ∧
    (∀ key ∈ keys, key.opcode.toNat ≤ 78 ∧ key.data.length ≤ 520) ∧
    m ≤ keys.length ∧ keys.length ≤ 20 ∧ script.length ≤ 10000

/-- At most 20 signatures are required. -/
theorem MultisigScript.count_le (lock : MultisigScript script m keys) : m ≤ 20 := by
  obtain ⟨_, _, _, _, _, _, _, enough, limit, _⟩ := lock
  exact enough.trans limit

/-! ## Reading tokens in order -/

/-- Two complete scripts in a row are a complete script. -/
theorem Parses.append {more : List UInt8} (first : Parses bytes) (last : Parses more) :
    Parses (bytes ++ more) := by
  have all := first.readAll_append more
  unfold Parses at first last ⊢
  rw [all, List.map_append, List.sum_append, first, last, List.length_append]

/-- The first recorded token of a complete script is its first read, and the
rest of the script records the remaining tokens. -/
theorem parses_first (parsed : Parses bytes) (all : Token.readAll bytes = token :: tokens) :
    ∃ tail rest, bytes = token.opcode :: tail ∧
      Token.read token.opcode tail = some (token, rest) ∧ Parses rest ∧
      Token.readAll rest = tokens := by
  cases bytes with
  | nil => simp [Token.readAll] at all
  | cons op tail =>
    obtain ⟨head, rest, read, valid⟩ := (parses_cons ..).mp parsed
    rw [Token.readAll_of_read_some read] at all
    obtain ⟨rfl, after⟩ := List.cons.inj all
    have first := (Token.read_consumes read).1
    subst op
    exact ⟨tail, rest, rfl, read, valid, after⟩

/-- Data pushes at the front of a script push their payloads in order and
leave the bytes that record the remaining tokens. -/
theorem run_leadingPushes (c : Context) (s : ExecState) (parsed : Parses bytes)
    (all : Token.readAll bytes = tokens ++ more)
    (bounds : ∀ token ∈ tokens, token.opcode.toNat ≤ 78 ∧ token.data.length ≤ 520)
    (active : s.conditions = [])
    (room : s.stack.length + s.altStack.length + tokens.length ≤ 1000) :
    ∃ rest, Parses rest ∧ Token.readAll rest = more ∧
      run c bytes s = run c rest { s with
        stack := (tokens.map Token.data).reverse ++ s.stack
        opcodePosition := s.opcodePosition + tokens.length } := by
  induction tokens generalizing bytes s with
  | nil => exact ⟨bytes, parsed, all, by simp⟩
  | cons token tokens ih =>
    obtain ⟨tail, next, rfl, read, valid, after⟩ := parses_first parsed all
    obtain ⟨⟨push, bound⟩, others⟩ := List.forall_mem_cons.mp bounds
    simp only [List.length_cons] at room
    obtain ⟨rest, good, left, same⟩ := ih (s := { s with
      stack := token.data :: s.stack, opcodePosition := s.opcodePosition + 1 }) valid after others
      active (by simp only [List.length_cons]; omega)
    refine ⟨rest, good, left, ?_⟩
    rw [run_cons_of_read _ read, step_push push bound (by simp [active]) (by omega)]
    dsimp only
    rw [same]
    simp [Nat.add_comm, Nat.add_left_comm]

/-- A count token pushes some item that reads as the count. -/
theorem CountToken.step (count : CountToken token n) (c : Context) (k : Nat) (s : ExecState)
    (active : s.conditions = []) (room : s.stack.length + s.altStack.length < 1000) :
    ∃ item, readNumber item = .ok n ∧ Interpreter.step c token k s =
      .ok { s with stack := item :: s.stack, opcodePosition := s.opcodePosition + 1 } := by
  obtain ⟨op, data⟩ := token
  rcases count with ⟨rfl, code, low, high⟩ | ⟨push, reads⟩
  · dsimp only at code
    refine ⟨ScriptNum.encode n, readNumber_encode (by rw [abs_of_nonneg (by omega)]; omega), ?_⟩
    rw [step_smallNumber (by omega) (by omega) active room, code]
    simp
  refine ⟨data, reads, step_push push ?_ (by simp [active]) room⟩
  unfold readNumber at reads
  split at reads
  · rename_i value found
    exact ((ScriptNum.read_eq_some_iff ..).mp found).1.trans (by decide)
  cases reads

/-! ## Templates -/

/-- A witness program always reads as exactly two tokens. -/
theorem witnessProgram_tokens {value : Nat} {program : List UInt8}
    (shape : witnessProgram? script = some (value, program)) :
    (Token.readAll script).length = 2 := by
  match script with
  | [] | [_] => cases shape
  | op :: size :: tail =>
    simp only [witnessProgram?] at shape
    by_cases valid : 4 ≤ (op :: size :: tail).length ∧ (op :: size :: tail).length ≤ 42 ∧
        (op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)) ∧
        size.toNat + 2 = (op :: size :: tail).length
    swap
    · rw [ite_eq_right valid] at shape
      cases shape
    obtain ⟨_, high, start, fits⟩ := valid
    simp only [List.length_cons] at high fits
    have width : size = UInt8.ofNat tail.length := by
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      omega
    have first : Token.read op (size :: tail) = some (⟨op, []⟩, size :: tail) := by
      rcases start with rfl | ⟨low, _⟩
      · simp [Token.read, Token.directPushLength, Token.lengthFieldSize,
          Serialize.decodeBitVecLE]
      exact Token.read_of_lt (by omega) _
    have second : Token.read size tail = some (⟨size, tail⟩, []) := by
      have push := read_directPush (data := tail) (by omega)
      rwa [← width] at push
    rw [Token.readAll_of_read_some first, Token.readAll_of_read_some second]
    simp [Token.readAll]

/-- The script records at least three tokens and starts with a number, so it
is not a witness program or P2SH. -/
theorem MultisigScript.noTemplates (lock : MultisigScript script m keys) :
    witnessProgram? script = none ∧ isPayToScriptHash script = false := by
  obtain ⟨required, total, parsed, all, count, _⟩ := lock
  constructor
  · cases shape : witnessProgram? script with
    | none => rfl
    | some pair =>
      have two := witnessProgram_tokens shape
      rw [all] at two
      simp at two
  obtain ⟨tail, _, rfl, _⟩ := parses_first parsed all
  have ne : required.opcode ≠ 0xa9 := by
    intro same
    rcases count with ⟨_, code, _, high⟩ | ⟨push, _⟩
    · rw [same] at code
      simp only [UInt8.reduceToNat] at code
      omega
    rw [same] at push
    exact absurd push (by decide)
  simp [isPayToScriptHash, ne]

/-! ## The answer -/

/-- The last OP_CHECKMULTISIG of a script pops its operands and leaves the
answer for the script code, here the whole script. -/
theorem run_lastCheckMultiSig (c : Context) (s : ExecState) {total required : List UInt8}
    {pubkeys rest : List (List UInt8)}
    (checker : c.checker = ctx.signatureChecker none none) (ecdsa : c.sigVersion ≠ .tapscript)
    (stack : s.stack = total :: (pubkeys.reverse ++ required :: (sigs.reverse ++ dummy :: rest)))
    (readTotal : readNumber total = .ok pubkeys.length)
    (readRequired : readNumber required = .ok sigs.length)
    (enough : sigs.length ≤ pubkeys.length) (limit : pubkeys.length ≤ 20)
    (alt : s.altStack = []) (active : s.conditions = []) (count : s.opCount = 0)
    (whole : s.codeSeparator = none) (room : rest.length ≤ 900) :
    (run c [0xae] s).map (·.stack) =
      (multisigAnswer c.flags ctx c.sigVersion c.script dummy sigs pubkeys).map
        fun ok => encodeBool ok :: rest := by
  have pre : c.sigVersion.isPreTapscript = true := by
    cases mode : c.sigVersion <;> simp_all [SigVersion.isPreTapscript]
  have sigOp : Opcode.ofByte 0xae = .checkMultiSig false := rfl
  obtain ⟨items, others, conds, ops, position, separator, weight⟩ := s
  dsimp only at stack alt active count whole
  subst stack alt active count whole
  let next : ExecState := ⟨total :: (pubkeys.reverse ++ required :: (sigs.reverse ++
    dummy :: rest)), [], [], 1, position, none, weight⟩
  have rule : checkMultiSig c false next = _ := checkMultiSig_answer c next checker ecdsa rfl
    readTotal readRequired enough limit (by simp only [next]; omega)
  have code : scriptCode c next = c.script := rfl
  rw [code] at rule
  rw [run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, pre, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self, zero_add,
    Nat.not_ofNat_lt_one, sigOp, Opcode.isDisabled, Bool.false_eq_true, List.all_nil, execute]
  rw [rule]
  cases multisigAnswer c.flags ctx c.sigVersion c.script dummy sigs pubkeys with
  | error e => rfl
  | ok bit =>
    simp [Except.map, checkStackSize, next, run_nil, show ¬ 1000 ≤ rest.length by omega]

/-- An m-of-n script consumes `m` signatures and the extra item below them
and leaves the multisig answer, with the whole script as script code. -/
theorem MultisigScript.answers (lock : MultisigScript script m keys) (count : sigs.length = m)
    (ecdsa : version ≠ .tapscript) :
    Answers flags ctx version script (sigs.reverse ++ [dummy])
      (multisigAnswer flags ctx version script dummy sigs (keys.map Token.data)) := by
  intro rest room
  subst count
  obtain ⟨required, total, parsed, all, first, last, bounds, enough, limit, size⟩ := lock
  simp only [eval, evalState]
  rw [ite_eq_right (by simp; omega)]
  generalize same : (⟨flags, version, ctx.signatureChecker none none, script⟩ : Context) = c
  have start : (sigs.reverse ++ [dummy] ++ rest).length ≤ 921 := by simp; omega
  obtain ⟨tail, afterCount, bytes, read, valid, others⟩ := parses_first parsed all
  obtain ⟨low, lowReads, lowStep⟩ := first.step c (c.script.length - afterCount.length)
    (ExecState.initial (sigs.reverse ++ [dummy] ++ rest) 0) rfl
    (by simp only [ExecState.initial, List.length_nil]; omega)
  obtain ⟨afterKeys, valid, others, keyRun⟩ := run_leadingPushes c
    { ExecState.initial (sigs.reverse ++ [dummy] ++ rest) 0 with
      stack := low :: (sigs.reverse ++ [dummy] ++ rest)
      opcodePosition := 0 + 1 } valid others bounds rfl
    (by simp only [ExecState.initial, List.length_cons, List.length_nil]; omega)
  obtain ⟨tail2, final, rfl, read2, valid, others⟩ := parses_first valid others
  obtain ⟨high, highReads, highStep⟩ := last.step c (c.script.length - final.length)
    { ExecState.initial (sigs.reverse ++ [dummy] ++ rest) 0 with
      stack := (keys.map Token.data).reverse ++ low :: (sigs.reverse ++ [dummy] ++ rest)
      opcodePosition := 0 + 1 + keys.length } rfl
    (by simp only [ExecState.initial, List.length_append, List.length_reverse, List.length_map,
          List.length_cons, List.length_nil] at start ⊢; omega)
  obtain ⟨tail3, done, rfl, read3, valid, nothing⟩ := parses_first valid others
  have empty : done = [] := by
    rw [Parses, nothing, List.map_nil, List.sum_nil] at valid
    exact List.length_eq_zero_iff.mp valid.symm
  subst done
  rw [Token.read_of_lt (by decide)] at read3
  cases read3
  rw [bytes, run_cons_of_read _ read, lowStep]
  dsimp only
  simp only [ExecState.initial] at keyRun highStep ⊢
  rw [keyRun, run_cons_of_read _ read2, highStep]
  dsimp only
  have finish := run_lastCheckMultiSig (ctx := ctx) (sigs := sigs) (dummy := dummy) (rest := rest)
    (pubkeys := keys.map Token.data) (total := high) (required := low) c
    ⟨high :: ((keys.map Token.data).reverse ++ low :: (sigs.reverse ++ [dummy] ++ rest)), [], [],
      0, 0 + 1 + keys.length + 1, none, 0⟩ (by rw [← same]) (by rw [← same]; exact ecdsa)
    (by simp) (by simpa using highReads) lowReads (by simpa using enough) (by simpa using limit)
    rfl rfl rfl rfl room
  rw [← same, bytes] at finish ⊢
  exact finish

/-! ## The canonical script -/

/-- A small-integer opcode is a count token and reads without operands. -/
theorem countToken_small (low : 1 ≤ n) (high : n ≤ 16) :
    CountToken ⟨UInt8.ofNat (0x50 + n), []⟩ n ∧ ∀ rest,
      Token.read (UInt8.ofNat (0x50 + n)) rest = some (⟨UInt8.ofNat (0x50 + n), []⟩, rest) := by
  have code : (UInt8.ofNat (0x50 + n)).toNat = 0x50 + n := by simp; omega
  exact ⟨.inl ⟨rfl, code, low, high⟩, Token.read_of_lt (by omega)⟩

/-- The usual script with 1 to 16 keys of at most 520 bytes, and at least one
required signature, has this shape. -/
theorem multisigScript_canonical {pubkeys : List (List UInt8)} (low : 1 ≤ m)
    (enough : m ≤ pubkeys.length) (limit : pubkeys.length ≤ 16)
    (bound : ∀ key ∈ pubkeys, key.length ≤ 520) :
    ∃ keys, MultisigScript (multisigScript m pubkeys) m keys ∧ keys.map Token.data = pubkeys := by
  obtain ⟨keys, seq, same⟩ := DataPushes.encoded pubkeys bound
  have count : keys.length = pubkeys.length := by rw [← same, List.length_map]
  obtain ⟨first, readFirst⟩ := countToken_small low (enough.trans limit)
  obtain ⟨last, readLast⟩ := countToken_small (low.trans enough) limit
  have opRead : Token.read 0xae [] = some (⟨0xae, []⟩, []) := Token.read_of_lt (by decide) _
  have tailAll : Token.readAll [UInt8.ofNat (0x50 + pubkeys.length), 0xae] =
      [⟨UInt8.ofNat (0x50 + pubkeys.length), []⟩, ⟨0xae, []⟩] := by
    rw [Token.readAll_of_read_some (readLast _), Token.readAll_of_read_some opRead]
    simp [Token.readAll]
  have tailParses : Parses [UInt8.ofNat (0x50 + pubkeys.length), 0xae] :=
    (parses_cons ..).mpr ⟨_, _, readLast _, (parses_cons ..).mpr ⟨_, _, opRead, parses_nil⟩⟩
  have size := seq.length_le
  refine ⟨keys, ⟨_, _, (parses_cons ..).mpr ⟨_, _, readFirst _, ?_⟩, ?_, first, count ▸ last,
    seq.bounds, by omega, by omega, ?_⟩, same⟩
  · exact seq.parses.append tailParses
  · rw [multisigScript, Token.readAll_of_read_some (readFirst _), seq.parses.readAll_append,
      seq.readAll, tailAll, count]
  simp only [multisigScript, List.length_cons, List.length_append, List.length_nil]
  omega

end BtcLean.Impl.ISA.Spend
