import BtcLean.Impl.ISA.RV64.EvalNops
import BtcLean.Impl.ISA.RV64.EvalMalformed
import BtcLean.Impl.ISA.Spend.RunNop

/-!
  # Relating the active RV64 reader to the remaining Script bytes

  A legal OP_NOP prefix keeps the stack and work vectors unchanged.
  The next token may be malformed. At count 201 any counted opcode
  takes the error branch and the unread suffix is unrestricted.

  Checked claims:
  * An OP_NOP prefix ending in exhaustion, a malformed push or a
    counted opcode at the limit satisfies the domain predicate.
  * A successful token read in this domain either advances the
    base interpreter one OP_NOP or raises the operation count error.
  * A live machine cursor reads the next width-one opcode under the
    original script permissions and preserves the two-frame bound.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Token ScriptError)
open BtcLean.Impl.ISA.Spend (nopState)

set_option maxRecDepth 8192

/-- After a legal prefix, a readable token must be OP_NOP while room
remains and must be counted at the limit. Malformed reads are allowed. -/
def NopProgram (bytes : List UInt8) : Prop :=
  ∀ {k : Nat} {op : UInt8} {tail token rest},
    bytes = List.replicate k 97 ++ op :: tail → k ≤ 201 →
    Token.read op tail = some (token, rest) →
    (k < 201 ∧ op = 97) ∨ (k = 201 ∧ 96 < op.toNat)

/-- A legal OP_NOP prefix may end, meet a malformed push or, after
201 operations, meet any opcode above OP_16 with arbitrary later bytes. -/
theorem nopProgram_of_prefix {n : Nat} {ending : List UInt8}
    (last : ending = [] ∨ ∃ op tail, ending = op :: tail ∧
      (Token.read op tail = none ∨ (n = 201 ∧ 96 < op.toNat))) :
    NopProgram (List.replicate n 97 ++ ending) := by
  intro k op tail token rest shape limit read
  rcases lt_trichotomy k n with lt | rfl | gt
  · have first := congrArg (List.drop k) shape
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
      show n - k = (n - k - 1) + 1 by omega, List.replicate_succ, List.cons_append,
      List.drop_left' (by simp : (List.replicate k (97 : UInt8)).length = k)] at first
    obtain ⟨rfl, _⟩ := List.cons.inj first
    by_cases room : k < 201
    · exact .inl ⟨room, rfl⟩
    exact .inr ⟨by omega, by decide⟩
  · have endEq := List.append_cancel_left shape
    rcases last with rfl | ⟨o, t, rfl, bad | full⟩
    · contradiction
    · cases endEq
      rw [bad] at read
      contradiction
    · cases endEq
      exact .inr full
  · have first := congrArg (List.drop n) shape
    rw [List.drop_left' (by simp : (List.replicate n (97 : UInt8)).length = n),
      List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
      show k - n = (k - n - 1) + 1 by omega, List.replicate_succ, List.cons_append] at first
    rcases last with rfl | ⟨o, t, rfl, bad | full⟩
    · contradiction
    · cases first
      rw [Script.Interpreter.Token.read_of_lt (by decide)] at bad
      contradiction
    · omega

/-- At a live cursor the interpreter waits to enter the reader.
At exhaustion the last decoded OP_NOP still has to retire. -/
def NopCursor (p : Permissions) (m : Memory) (r : Nat → Word)
    (base sp guard canary data stop : Word) (bytes : List UInt8)
    (stack : List (List UInt8)) (rest : List UInt8) (state : ExecState) (s : State) : Prop :=
  ∃ k, bytes = List.replicate k 97 ++ rest ∧ state = nopState stack k k ∧ k ≤ 201 ∧
    CheckedTrace p ⟨base, r, m⟩ s ∧ AfterRead r m s.mem sp ∧
    ∃ saved, ExitFrame p saved s.mem base sp guard canary r ∧
      match rest with
      | [] => ∃ i, k = i + 1 ∧ data + word i + 1 = stop ∧
          DecodedAt base sp (data + word i) stop i i 97 r s
      | _ :: _ => Waiting base sp (data + word k) stop k k r s

variable {p : Permissions} {r : Nat → Word} {m : Memory} {k : Nat}
  {base sp guard canary data stop : Word} {bytes tail rest : List UInt8}
  {stack : List (List UInt8)} {op : UInt8} {token : Token} {s : State}

/-- On a successfully read token, the interpreter either consumes
one OP_NOP or fails before dispatching the next counted opcode. -/
theorem NopProgram.action (program : NopProgram bytes) (ctx : Context)
    (version : ctx.sigVersion = .base) (depth : stack.length ≤ 1000)
    (shape : bytes = List.replicate k 97 ++ op :: tail) (limit : k ≤ 201)
    (read : Token.read op tail = some (token, rest)) (nextByte : Nat) :
    (k < 201 ∧ op = 97 ∧ rest = tail ∧
      Script.Interpreter.step ctx token nextByte (nopState stack k k) =
        .ok (nopState stack (k + 1) (k + 1))) ∨
    (k = 201 ∧ 96 < op.toNat ∧
      Script.Interpreter.step ctx token nextByte (nopState stack k k) = .error .opCount) := by
  rcases program shape limit read with ⟨room, rfl⟩ | ⟨rfl, high⟩
  · rw [Script.Interpreter.Token.read_of_lt (by decide)] at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    exact .inl ⟨room, rfl, rfl, Spend.stepNop ctx version depth k k nextByte room⟩
  · rw [Script.Interpreter.Token.read_of_lt (by omega)] at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    exact .inr ⟨rfl, high, Spend.stepOverLimit ctx version stack 201 nextByte high⟩

/-- Reading one width-one token at the represented offset updates the
cursor, preserves the frame and keeps the original caller available. -/
theorem readNopCursor {saved : Memory}
    (prog : Program p m base sp guard canary r data stop bytes)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length)
    (run : CheckedTrace p ⟨base, r, m⟩ s)
    (waiting : Waiting base sp (data + word k) stop k k r s)
    (frame : AfterRead r m s.mem sp) (exit : ExitFrame p saved s.mem base sp guard canary r)
    (shape : bytes = List.replicate k 97 ++ op :: tail) (high : 96 < op.toNat) :
    CheckedArrives p s (fun u =>
      DecodedAt base sp (data + word k) stop k k op r u ∧
      AfterRead r m u.mem sp ∧ ExitFrame p saved u.mem base sp guard canary r) := by
  exact readAt prog apart readable run waiting frame exit
    (by rw [shape]; exact List.drop_left' (by simp)) (.inr (by omega))

end BtcLean.Impl.ISA.RV64.Eval
