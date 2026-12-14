import BtcLean.Impl.ISA.Spend.Constants
import BtcLean.Impl.ISA.Spend.Parse
import BtcLean.Script.Interpreter.Skip

/-!
  # Spending a sequence of nonempty data pushes

  Each independent token read consumes the exact prefix and leaves
  the bytes for the next read. The first push excludes a witness
  version, even in a two-token script. The stack holds the payloads
  in reverse order and only its final top determines legacy truth.

  Checked claims:
  * Every such script parses and misses P2SH and native witness.
  * Within the stack limit, execution pushes all data in order.
  * With an empty scriptSig, scriptCheck accepts precisely a true
    top item with no unexpected witness.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- Each successful read yields 1 to 520 bytes of data and the
last read exhausts the script. Tokens are in execution order. -/
structure PushSequence (bytes : List UInt8) (tokens : List Token) : Prop where
  /-- Every byte belongs to a complete token. -/
  parses : Parses bytes
  /-- Reading the whole script gives exactly the recorded tokens. -/
  readAll : Token.readAll bytes = tokens
  /-- Every token supplies a nonempty payload within the element limit. -/
  bounds : ∀ token ∈ tokens, 0 < token.data.length ∧ token.data.length ≤ 520

variable {op : UInt8} {bytes suffix rest : List UInt8} {token : Token} {tokens : List Token}

/-- Only direct pushes and the three length-prefixed pushes can
produce nonempty token data, regardless of the remaining script. -/
theorem pushBounds (parse : Token.read op suffix = some (token, rest))
    (pos : 0 < token.data.length) :
    1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78 := by
  rw [(Token.read_consumes parse).1]
  constructor
  · have nz : op ≠ 0 := by
      intro zero
      subst op
      have h : Token.read 0 suffix = some (⟨0, []⟩, suffix) := by
        simp [Token.read, Token.directPushLength, Token.lengthFieldSize,
          Serialize.decodeBitVecLE]
      rw [h] at parse
      cases parse
      exact Nat.lt_irrefl 0 pos
    exact Nat.pos_of_ne_zero fun eq => nz (UInt8.toNat_inj.mp eq)
  by_contra! high
  rw [Token.read_of_lt high] at parse
  cases parse
  exact Nat.lt_irrefl 0 pos

/-- The empty script has no more tokens. -/
theorem PushSequence.nil : PushSequence [] [] :=
  ⟨parses_nil, by simp [Token.readAll], by simp⟩

/-- A complete push followed by a push sequence records that push
before the remaining tokens. -/
theorem PushSequence.cons (parse : Token.read op suffix = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (next : PushSequence rest tokens) : PushSequence (op :: suffix) (token :: tokens) := by
  refine ⟨(parses_cons ..).mpr ⟨_, _, parse, next.parses⟩, ?_, ?_⟩
  · rw [Token.readAll_of_read_some parse, next.readAll]
  · exact List.forall_mem_cons.mpr ⟨⟨pos, bound⟩, next.bounds⟩

/-- A nonempty script starts with a complete nonempty push and
leaves another push sequence. -/
theorem PushSequence.read (seq : PushSequence (op :: suffix) tokens) :
    ∃ head rest more, tokens = head :: more ∧ Token.read op suffix = some (head, rest) ∧
      0 < head.data.length ∧ head.data.length ≤ 520 ∧ PushSequence rest more := by
  obtain ⟨head, tail, parse, valid⟩ := (parses_cons ..).mp seq.parses
  have eq := seq.readAll
  rw [Token.readAll_of_read_some parse] at eq
  subst tokens
  obtain ⟨⟨pos, bound⟩, more⟩ := List.forall_mem_cons.mp seq.bounds
  exact ⟨head, tail, _, rfl, parse, pos, bound, valid, rfl, more⟩

/-- A complete sequence has no bytes left exactly when it has no
tokens left. -/
theorem PushSequence.nil_iff (seq : PushSequence bytes tokens) : bytes = [] ↔ tokens = [] := by
  cases bytes with
  | nil => simp [← seq.readAll, Token.readAll]
  | cons op rest =>
    obtain ⟨_, _, _, eq, _⟩ := seq.read
    simp [eq]

/-- The actual reader suffix carries the remaining push sequence. -/
theorem PushSequence.tail (seq : PushSequence (op :: suffix) (token :: tokens))
    (parse : Token.read op suffix = some (token, rest)) : PushSequence rest tokens := by
  obtain ⟨_, _, _, eq, h, _, _, more⟩ := seq.read
  rw [parse] at h
  cases h
  cases eq
  exact more

/-- Neither template can begin with a nonempty data push. The
empty script also fails both template checks. -/
theorem PushSequence.noTemplates (seq : PushSequence bytes tokens) :
    isPayToScriptHash bytes = false ∧ witnessProgram? bytes = none := by
  cases bytes with
  | nil => exact ⟨rfl, rfl⟩
  | cons op suffix =>
    obtain ⟨_, _, _, _, parse, pos, _⟩ := seq.read
    have bounds := pushBounds parse pos
    rw [(Token.read_consumes parse).1] at bounds
    have nz : op ≠ 0 := by intro eq; rw [eq] at bounds; exact absurd bounds.1 (by decide)
    have ne : op ≠ 0xa9 := by intro eq; rw [eq] at bounds; exact absurd bounds.2 (by decide)
    constructor
    · simp [isPayToScriptHash, ne]
    cases suffix with
    | nil => rfl
    | cons b rest => simp [witnessProgram?, nz, show ¬81 ≤ op.toNat by omega]

/-- With no open conditionals and room for the new items, running
a push sequence prepends its payloads in reverse order and advances
the opcode position once per item. -/
theorem PushSequence.run (seq : PushSequence bytes tokens) (ctx : Context) (s : ExecState)
    (active : s.conditions = [])
    (room : s.stack.length + s.altStack.length + tokens.length ≤ 1000) :
    Interpreter.run ctx bytes s =
      .ok { s with
        stack := (tokens.map Token.data).reverse ++ s.stack
        opcodePosition := s.opcodePosition + tokens.length } := by
  induction tokens generalizing bytes s with
  | nil =>
    rw [seq.nil_iff.mpr rfl]
    simp [run_nil, show s.conditions.isEmpty = true by rw [active]; rfl]
  | cons token tokens ih =>
    cases bytes with
    | nil => exact absurd (seq.nil_iff.mp rfl) (by simp)
    | cons op suffix =>
      obtain ⟨_, _, _, eq, parse, pos, bound, more⟩ := seq.read
      cases eq
      simp only [List.length_cons] at room
      rw [run_cons_of_read _ parse, step_push (pushBounds parse pos).2 bound
        (by simp [active]) (by omega)]
      dsimp only
      rw [ih more]
      · simp [Nat.add_comm, Nat.add_left_comm]
      · exact active
      simp only [List.length_cons]
      omega

/-- The independent base evaluator returns every pushed payload
with the last item on top. -/
theorem eval_pushSequence (flags : Flags) (checker : SignatureChecker)
    (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (count : tokens.length ≤ 1000) :
    eval flags .base checker 0 bytes [] = .ok (tokens.map Token.data).reverse := by
  simp only [eval, evalState]
  rw [ite_eq_right (by simp; omega), seq.run _ _ rfl (by simpa [ExecState.initial] using count)]
  simp [Except.map, ExecState.initial]

/-- The last item determines truth. An empty stack is false. -/
def pushTruth (tokens : List Token) : Bool :=
  match (tokens.map Token.data).reverse with
  | [] => false
  | top :: _ => castToBool top

/-- An empty stack or false last item fails before witness checks.
Otherwise an enabled witness check requires an empty witness. -/
theorem verifyScript_pushSequence (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (count : tokens.length ≤ 1000) :
    verifyScript flags ctx [] bytes witness =
      if pushTruth tokens then
        if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok ()
      else .error .evalFalse := by
  obtain ⟨no, miss⟩ := seq.noTemplates
  cases last : (tokens.map Token.data).reverse with
  | nil =>
    simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
      eval_pushSequence flags _ seq size count, no, miss, pushTruth, last]
    rfl
  | cons top _ =>
    simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
      eval_pushSequence flags _ seq size count, no, miss, pushTruth, last]
    cases castToBool top <;> cases flags.witness <;> cases flags.p2sh <;> rfl

/-- With an empty unlocking script and an exhausted sequence of
legal data pushes, the selected input passes precisely for a true
last payload and no unexpected witness. -/
theorem scriptCheck_pushSequence (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (count : tokens.length ≤ 1000) :
    scriptCheck flags coins i tx =
      (pushTruth tokens && !(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_pushSequence flags _ _ seq size count]
  cases pushTruth tokens <;> cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl

end BtcLean.Impl.ISA.Spend
