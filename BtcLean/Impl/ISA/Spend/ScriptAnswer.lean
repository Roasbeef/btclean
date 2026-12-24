import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Impl.ISA.Spend.DataPushes

/-!
  # Scripts that ask for one signature

  P2PK and P2PKH scripts ask one signature question, wherever they appear:
  in an output, in a P2SH redeem script or in a witness script. This module
  says what running such a script means, independent of the spend around it.
  The spend rules can then treat both templates alike.

  Checked claims:
  * `<key> OP_CHECKSIG` answers its signature for a key of 0 to 520 bytes
    under any push opcode.
  * The key-hash script compares the hash first. A mismatch is EQUALVERIFY,
    whatever the signature encoding.
  * Both hold for base and witness v0 with other items below the operands.
  * Neither script is a witness program or P2SH.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {ctx : SpendContext} {version : SigVersion}
  {script signature pubkey hash : List UInt8} {key : Token}

/-- Running the script with `items` on top of the stack consumes them and
leaves the answer as a Boolean on top of the other items, or fails with the
answer's error. The top item comes first. -/
def Answers (flags : Flags) (ctx : SpendContext) (version : SigVersion) (script : List UInt8)
    (items : List (List UInt8)) (answer : Except ScriptError Bool) : Prop :=
  ∀ rest : List (List UInt8), rest.length ≤ 900 →
    eval flags version (ctx.signatureChecker none none) 0 script (items ++ rest) =
      answer.map fun ok => encodeBool ok :: rest

/-- The last OP_CHECKSIG of a script pops its key and signature and leaves
the answer for the script code, here the whole script. -/
theorem run_lastCheckSig (c : Context) (s : ExecState) {rest : List (List UInt8)}
    (checker : c.checker = ctx.signatureChecker none none) (ecdsa : c.sigVersion ≠ .tapscript)
    (stack : s.stack = pubkey :: signature :: rest) (alt : s.altStack = [])
    (active : s.conditions = []) (count : s.opCount ≤ 200) (whole : s.codeSeparator = none)
    (room : rest.length ≤ 900) :
    (run c [0xac] s).map (·.stack) =
      (checkSigAnswer c.flags ctx c.sigVersion c.script signature pubkey).map
        fun ok => encodeBool ok :: rest := by
  have pre : c.sigVersion.isPreTapscript = true := by
    cases version : c.sigVersion <;> simp_all [SigVersion.isPreTapscript]
  have sigOp : Opcode.ofByte 172 = .checkSig false := rfl
  obtain ⟨items, others, conds, ops, position, separator, weight⟩ := s
  dsimp only at stack alt active count whole
  subst stack alt active whole
  let next : ExecState := ⟨pubkey :: signature :: rest, [], [], ops + 1, position, none, weight⟩
  have rule : checkSig c false next = _ := checkSig_answer c next checker ecdsa rfl
  have code : scriptCode c next = c.script := rfl
  rw [code] at rule
  rw [run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, pre, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self,
    show ¬ 201 < ops + 1 by omega, sigOp, Opcode.isDisabled, Bool.false_eq_true,
    List.all_nil, execute]
  rw [rule]
  cases checkSigAnswer c.flags ctx c.sigVersion c.script signature pubkey with
  | error e => rfl
  | ok bit =>
    simp [Except.map, checkStackSize, next, run_nil, show ¬ 1000 ≤ rest.length by omega]

/-! ## One key -/

/-- The script is a data push of the key followed by OP_CHECKSIG. The push
keeps its original opcode, and the key may have any length up to 520. -/
def KeyScript (script : List UInt8) (key : Token) : Prop :=
  Parses script ∧ Token.readAll script = [key, ⟨0xac, []⟩] ∧
    key.opcode.toNat ≤ 78 ∧ key.data.length ≤ 520

/-- The first read returns the key and leaves the single OP_CHECKSIG byte. -/
theorem KeyScript.read (lock : KeyScript script key) :
    ∃ tail, script = key.opcode :: tail ∧ Token.read key.opcode tail = some (key, [0xac]) := by
  obtain ⟨parsed, tokens, _, _⟩ := lock
  cases script with
  | nil => simp [Token.readAll] at tokens
  | cons op tail =>
    obtain ⟨token, rest, read, after⟩ := (parses_cons ..).mp parsed
    rw [Token.readAll_of_read_some read] at tokens
    obtain ⟨rfl, more⟩ := List.cons.inj tokens
    have first := (Token.read_consumes read).1
    subst op
    cases rest with
    | nil => simp [Token.readAll] at more
    | cons code final =>
      obtain ⟨item, rem, endRead, valid⟩ := (parses_cons ..).mp after
      rw [Token.readAll_of_read_some endRead] at more
      obtain ⟨rfl, nil⟩ := List.cons.inj more
      have second := (Token.read_consumes endRead).1
      simp only at second
      subst code
      rw [Parses, nil, List.map_nil, List.sum_nil] at valid
      have empty := List.length_eq_zero_iff.mp valid.symm
      subst rem
      rw [Token.read_of_lt (by decide)] at endRead
      cases endRead
      exact ⟨tail, rfl, read⟩

/-- A push header, a key of at most 520 bytes and one opcode fit in 526
bytes. -/
theorem KeyScript.length_le (lock : KeyScript script key) : script.length ≤ 526 := by
  have bound := lock.2.2.2
  obtain ⟨tail, rfl, read⟩ := lock.read
  have size := (Token.read_consumes read).2.2.2
  unfold Token.byteSize Token.lengthFieldSize at size
  simp only [List.length_cons, List.length_nil] at size ⊢
  split_ifs at size <;> omega

/-- A canonical push of at most 520 bytes followed by OP_CHECKSIG is such a
script for that key. -/
theorem keyScript_pushEncoding (bound : pubkey.length ≤ 520) :
    ∃ op, KeyScript (pushEncoding pubkey ++ [0xac]) ⟨op, pubkey⟩ := by
  obtain ⟨op, tail, bytes, push, read⟩ := read_pushEncoding bound
  have full := Token.read_append (extra := [0xac]) read
  rw [List.nil_append] at full
  have last : Token.read 0xac [] = some (⟨0xac, []⟩, []) := Token.read_of_lt (by decide) []
  rw [bytes, List.cons_append]
  refine ⟨op, (parses_cons ..).mpr ⟨_, _, full, (parses_cons ..).mpr ⟨_, _, last, parses_nil⟩⟩,
    ?_, by dsimp only; omega, bound⟩
  rw [Token.readAll_of_read_some full, Token.readAll_of_read_some last, Token.readAll]

/-- The script starts with a data push, so it cannot be P2SH. A push of no
bytes leaves it too short for a witness program. -/
theorem KeyScript.noTemplates (lock : KeyScript script key) :
    witnessProgram? script = none ∧ isPayToScriptHash script = false := by
  have push := lock.2.2.1
  obtain ⟨tail, rfl, read⟩ := lock.read
  generalize key.opcode = op at push read
  have ne : op ≠ 0xa9 := by rintro rfl; exact absurd push (by decide)
  refine ⟨?_, by simp [isPayToScriptHash, ne]⟩
  by_cases zero : op = 0
  · subst op
    have direct : Token.read 0 tail = some (⟨0, []⟩, tail) := by
      simp [Token.read, Token.directPushLength, Token.lengthFieldSize, Serialize.decodeBitVecLE]
    rw [direct] at read
    cases read
    rfl
  cases tail with
  | nil => rfl
  | cons size rest => simp [witnessProgram?, zero, show ¬81 ≤ op.toNat by omega]

/-- `<key> OP_CHECKSIG` answers the signature on top of the stack under the
key, with the whole script as script code. -/
theorem KeyScript.answers (lock : KeyScript script key) (ecdsa : version ≠ .tapscript) :
    Answers flags ctx version script [signature]
      (checkSigAnswer flags ctx version script signature key.data) := by
  intro rest room
  have size := lock.length_le
  obtain ⟨_, _, push, bound⟩ := id lock
  obtain ⟨tail, bytes, read⟩ := lock.read
  simp only [eval, evalState]
  rw [ite_eq_right (by simp; omega)]
  have start : run ⟨flags, version, ctx.signatureChecker none none, script⟩ script
      (ExecState.initial ([signature] ++ rest) 0) =
      run ⟨flags, version, ctx.signatureChecker none none, script⟩ [0xac]
        ⟨key.data :: signature :: rest, [], [], 0, 1, none, 0⟩ := by
    rw [bytes, run_cons_of_read _ read,
      step_push push bound rfl (by simp [ExecState.initial]; omega)]
    rfl
  rw [start]
  exact run_lastCheckSig _ _ rfl ecdsa rfl rfl rfl (by simp) rfl room

/-! ## A key hash -/

/-- The key-hash script's answer. The hash comparison comes first and stops
with EQUALVERIFY. A matching key reaches the signature check. -/
def keyHashAnswer (flags : Flags) (ctx : SpendContext) (version : SigVersion)
    (hash signature pubkey : List UInt8) : Except ScriptError Bool :=
  if Hash160.hash160 pubkey = hash then
    checkSigAnswer flags ctx version (payToPubKeyHashScript hash) signature pubkey
  else .error .equalVerify

/-- The key-hash script consumes the key and the signature and leaves the
key-hash answer. -/
theorem keyHash_answers (size : hash.length = 20) (ecdsa : version ≠ .tapscript) :
    Answers flags ctx version (payToPubKeyHashScript hash) [pubkey, signature]
      (keyHashAnswer flags ctx version hash signature pubkey) := by
  intro rest room
  have pre : version.isPreTapscript = true := by
    cases version <;> simp_all [SigVersion.isPreTapscript]
  have dupOp : Opcode.ofByte 118 = .dup := rfl
  have hashOp : Opcode.ofByte 169 = .hash160 := rfl
  have equalOp : Opcode.ofByte 136 = .equal true := rfl
  simp only [eval, evalState]
  rw [ite_eq_right (by simp [keyHashLength size])]
  generalize same : (⟨flags, version, ctx.signatureChecker none none,
    payToPubKeyHashScript hash⟩ : Context) = c
  have mode : c.sigVersion.isPreTapscript = true := by rw [← same]; exact pre
  have fit : ¬ 1000 < rest.length + 1 + 1 + 1 := by omega
  have script : payToPubKeyHashScript hash = 118 :: 169 :: (pushEncoding hash ++ [136, 172]) := rfl
  rw [script, run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, mode, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self,
    ExecState.initial, zero_add, Nat.not_ofNat_lt_one, Opcode.isDisabled, dupOp,
    Bool.false_eq_true, List.all_nil, execute, applyShuffle, shuffle, checkStackSize,
    List.length_cons, add_zero, fit, List.cons_append, List.nil_append]
  rw [run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, mode, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self, Nat.reduceAdd,
    Order.lt_two_iff, Nat.not_ofNat_le_one, Opcode.isDisabled, hashOp, Bool.false_eq_true,
    List.all_nil, execute, hashTop, checkStackSize, List.length_cons, add_zero, fit]
  rw [run_pushEncoding_append (by omega) rfl
    (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, mode, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self, Nat.reduceAdd,
    Opcode.isDisabled, equalOp, Bool.false_eq_true, List.all_nil, execute, equal]
  unfold keyHashAnswer
  by_cases found : Hash160.hash160 pubkey = hash
  · simp only [found, ↓reduceIte, checkStackSize, List.length_cons, List.length_nil, add_zero,
      show ¬ 1000 < rest.length + 1 + 1 by omega]
    subst same
    exact run_lastCheckSig _ _ rfl ecdsa rfl rfl rfl (by simp) rfl room
  simp [found, Except.map]

/-- The key-hash script is not a witness program or P2SH. -/
theorem keyHash_noTemplates (size : hash.length = 20) :
    witnessProgram? (payToPubKeyHashScript hash) = none ∧
      isPayToScriptHash (payToPubKeyHashScript hash) = false :=
  ⟨witnessProgram?_keyHashScript hash, isPayToScriptHash_keyHashScript size⟩

end BtcLean.Impl.ISA.Spend
