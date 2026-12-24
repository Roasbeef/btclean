import BtcLean.Impl.ISA.Spend.KeyHashBoundedReads
import BtcLean.Script.Spend.EcdsaScripts

/-!
  # Unlocking scripts made of data pushes

  A legacy or P2SH input supplies its signatures, keys and redeem script as
  data pushes. Any of the 79 push opcodes may spell a push, and the payload
  may be empty. This module fixes the reads of the whole script and gives
  the stack it leaves, for any number of pushes.

  Checked claims:
  * The script runs under every flag set and leaves its payloads, the last
    one on top.
  * The script is push only, so it satisfies the P2SH rule.
  * It takes at most 525 bytes for each push.
  * The established nonempty sequences and the two bounded P2PKH reads are
    data pushes, and so is the canonical encoding of any short items.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- The script consists of exactly these data pushes. Each opcode is at most
OP_PUSHDATA4 and each payload has at most 520 bytes, possibly none. -/
structure DataPushes (bytes : List UInt8) (tokens : List Token) : Prop where
  /-- Every byte belongs to a complete token. -/
  parses : Parses bytes
  /-- Reading the whole script gives exactly the recorded tokens. -/
  readAll : Token.readAll bytes = tokens
  /-- Every token is a data push within the element limit. -/
  bounds : ∀ token ∈ tokens, token.opcode.toNat ≤ 78 ∧ token.data.length ≤ 520

variable {op : UInt8} {bytes suffix rest : List UInt8} {token signature key : Token}
  {tokens : List Token}

namespace DataPushes

/-- The empty script has no pushes. -/
theorem nil : DataPushes [] [] :=
  ⟨parses_nil, by simp [Token.readAll], by simp⟩

/-- A complete data push followed by data pushes is a longer sequence. -/
theorem cons (read : Token.read op suffix = some (token, rest)) (push : op.toNat ≤ 78)
    (bound : token.data.length ≤ 520) (next : DataPushes rest tokens) :
    DataPushes (op :: suffix) (token :: tokens) := by
  refine ⟨(parses_cons ..).mpr ⟨_, _, read, next.parses⟩, ?_, ?_⟩
  · rw [Token.readAll_of_read_some read, next.readAll]
  exact List.forall_mem_cons.mpr
    ⟨⟨by rw [(Token.read_consumes read).1]; exact push, bound⟩, next.bounds⟩

/-- A nonempty script starts with a data push and continues with the
remaining ones. -/
theorem read (seq : DataPushes (op :: suffix) tokens) :
    ∃ head rest more, tokens = head :: more ∧ Token.read op suffix = some (head, rest) ∧
      op.toNat ≤ 78 ∧ head.data.length ≤ 520 ∧ DataPushes rest more := by
  obtain ⟨head, tail, parse, valid⟩ := (parses_cons ..).mp seq.parses
  have eq := seq.readAll
  rw [Token.readAll_of_read_some parse] at eq
  subst tokens
  obtain ⟨⟨push, bound⟩, more⟩ := List.forall_mem_cons.mp seq.bounds
  rw [(Token.read_consumes parse).1] at push
  exact ⟨head, tail, _, rfl, parse, push, bound, valid, rfl, more⟩

/-- The script is empty exactly when it has no pushes. -/
theorem nil_iff (seq : DataPushes bytes tokens) : bytes = [] ↔ tokens = [] := by
  cases bytes with
  | nil => simp [← seq.readAll, Token.readAll]
  | cons op rest =>
    obtain ⟨_, _, _, eq, _⟩ := seq.read
    simp [eq]

/-- A header of at most five bytes and a payload of at most 520 bytes bound
the script by 525 bytes for each push. -/
theorem length_le (seq : DataPushes bytes tokens) : bytes.length ≤ 525 * tokens.length := by
  have encoded := seq.parses
  rw [Parses, seq.readAll] at encoded
  rw [← encoded]
  have bounds := seq.bounds
  clear encoded seq
  induction tokens with
  | nil => simp
  | cons token tokens ih =>
    obtain ⟨⟨_, bound⟩, more⟩ := List.forall_mem_cons.mp bounds
    have size : token.byteSize ≤ 525 := by
      unfold Token.byteSize Token.lengthFieldSize
      split_ifs <;> omega
    have := ih more
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- With room on the stack and no open conditional, the script prepends its
payloads in reverse order and advances the position once for each push. -/
theorem run (seq : DataPushes bytes tokens) (ctx : Context) (s : ExecState)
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
      obtain ⟨_, _, _, eq, parse, push, bound, more⟩ := seq.read
      cases eq
      simp only [List.length_cons] at room
      rw [run_cons_of_read _ parse,
        step_push (by rw [(Token.read_consumes parse).1]; exact push) bound (by simp [active])
          (by omega)]
      dsimp only
      rw [ih more]
      · simp [Nat.add_comm, Nat.add_left_comm]
      · exact active
      simp only [List.length_cons]
      omega

/-- At most 19 data pushes always fit the 10,000-byte script limit. -/
theorem fits (seq : DataPushes bytes tokens) (count : tokens.length ≤ 19) :
    bytes.length ≤ 10000 := by
  have := seq.length_le
  omega

/-- On an empty stack, data pushes within the script and stack limits leave
exactly their payloads, the last one on top, for every flag set and
checker. -/
theorem eval_of_fits (seq : DataPushes bytes tokens) (flags : Flags) (checker : SignatureChecker)
    (size : bytes.length ≤ 10000) (count : tokens.length ≤ 1000) :
    Script.eval flags .base checker 0 bytes [] = .ok (tokens.map Token.data).reverse := by
  simp only [Script.eval, evalState]
  rw [ite_eq_right (by simp; omega), seq.run _ _ rfl (by simp [ExecState.initial]; omega)]
  simp [Except.map, ExecState.initial]

/-- On an empty stack at most 19 data pushes of any size leave exactly their
payloads, the last one on top, for every flag set and checker. -/
theorem eval (seq : DataPushes bytes tokens) (flags : Flags) (checker : SignatureChecker)
    (count : tokens.length ≤ 19) :
    Script.eval flags .base checker 0 bytes [] = .ok (tokens.map Token.data).reverse :=
  seq.eval_of_fits flags checker (seq.fits count) (by omega)

/-- Data pushes satisfy the P2SH push-only rule. -/
theorem pushOnly (seq : DataPushes bytes tokens) : isPushOnly bytes = true := by
  induction tokens generalizing bytes with
  | nil => rw [seq.nil_iff.mpr rfl]; simp [isPushOnly]
  | cons token tokens ih =>
    cases bytes with
    | nil => exact absurd (seq.nil_iff.mp rfl) (by simp)
    | cons op suffix =>
      obtain ⟨_, _, _, eq, parse, push, _, more⟩ := seq.read
      cases eq
      rw [isPushOnly]
      split
      · rename_i no; rw [parse] at no; cases no
      rename_i yes
      rw [parse] at yes
      cases yes
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih more⟩

/-- The canonical pushes of items of at most 520 bytes are data pushes with
those payloads. -/
theorem encoded (items : List (List UInt8)) (bound : ∀ item ∈ items, item.length ≤ 520) :
    ∃ tokens, DataPushes (items.flatMap pushEncoding) tokens ∧ tokens.map Token.data = items := by
  induction items with
  | nil => exact ⟨[], nil, rfl⟩
  | cons item items ih =>
    obtain ⟨small, more⟩ := List.forall_mem_cons.mp bound
    obtain ⟨tokens, seq, same⟩ := ih more
    obtain ⟨op, tail, bytes, push, parse⟩ := read_pushEncoding small
    refine ⟨⟨op, item⟩ :: tokens, ?_, by simp [same]⟩
    rw [List.flatMap_cons, bytes, List.cons_append]
    exact cons (Token.read_append parse) push small seq

end DataPushes

/-- A sequence of nonempty pushes is a sequence of data pushes. -/
theorem PushSequence.dataPushes (seq : PushSequence bytes tokens) : DataPushes bytes tokens := by
  refine ⟨seq.parses, seq.readAll, ?_⟩
  induction tokens generalizing bytes with
  | nil => simp
  | cons token tokens ih =>
    cases bytes with
    | nil => exact absurd (seq.nil_iff.mp rfl) (by simp)
    | cons op suffix =>
      obtain ⟨_, _, _, eq, parse, pos, bound, more⟩ := seq.read
      cases eq
      exact List.forall_mem_cons.mpr ⟨⟨(pushBounds parse pos).2, bound⟩, ih more⟩

/-- The two bounded P2PKH reads are exactly two data pushes. -/
theorem boundedKeyHashReads_iff :
    BoundedKeyHashReads bytes signature key ↔ DataPushes bytes [signature, key] := by
  constructor
  · rintro ⟨parsed, tokens, push, bound, keyPush, limit⟩
    exact ⟨parsed, tokens, by simp [push, bound, keyPush, limit]⟩
  rintro ⟨parsed, tokens, bounds⟩
  have first := bounds signature (by simp)
  have last := bounds key (by simp)
  exact ⟨parsed, tokens, first.1, first.2, last.1, last.2⟩

end BtcLean.Impl.ISA.Spend
