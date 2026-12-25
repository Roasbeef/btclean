import BtcLean.Impl.ISA.Spend.SimpleScript

/-!
  # The storage requests of a script

  The machine proofs count how often the interpreter asks for storage. Each
  token may need one request for its payload, and each opcode has its own
  bound for its handler. The bound of a script is the sum.

  Checked claims:
  * `Budgeted.rule`: a proof about the script can go token by token.
  * `Budgeted.total`: every script has a bound if every opcode is covered.
  * `SimpleScript.budgeted`: 23 requests for each token are enough for the
    single-key templates.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The interpreter reads only opcodes with the property `P` from these
bytes, and `k` storage requests are enough: one for each token and `cost op`
for the handler of `op`. The bytes may end in a truncated push. -/
def Budgeted (P : UInt8 → Prop) (cost : UInt8 → Nat) : Nat → List UInt8 → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | k + 1, op :: tail => ∀ t after, Token.read op tail = some (t, after) →
      P op ∧ cost op ≤ k ∧ Budgeted P cost (k - cost op) after
termination_by k => k

namespace Budgeted

variable {P Q : UInt8 → Prop} {cost : UInt8 → Nat}

/-- The end of the script. -/
theorem done {k : Nat} : Budgeted P cost k [] := by
  cases k <;> (rw [Budgeted]; trivial)

/-- A truncated push. -/
theorem broken {k : Nat} {op : UInt8} {tail : List UInt8} (read : Token.read op tail = none) :
    Budgeted P cost (k + 1) (op :: tail) := by
  rw [Budgeted]
  intro _ _ other
  rw [read] at other
  cases other

/-- A complete token. -/
theorem token {k : Nat} {op : UInt8} {tail after : List UInt8} {t : Token}
    (read : Token.read op tail = some (t, after)) (covered : P op)
    (rest : Budgeted P cost k after) : Budgeted P cost (k + cost op + 1) (op :: tail) := by
  rw [Budgeted]
  intro _ _ other
  rw [read] at other
  cases other
  exact ⟨covered, Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩

/-- Induction over the tokens of a script. -/
@[elab_as_elim]
theorem rule {motive : ∀ (k : Nat) (code : List UInt8), Budgeted P cost k code → Prop}
    (done : ∀ {k : Nat}, motive k [] .done)
    (broken : ∀ {k : Nat} {op : UInt8} {tail : List UInt8} (read : Token.read op tail = none),
      motive (k + 1) (op :: tail) (.broken read))
    (token : ∀ {k : Nat} {op : UInt8} {tail after : List UInt8} {t : Token}
      (read : Token.read op tail = some (t, after)) (covered : P op)
      (rest : Budgeted P cost k after), motive k after rest →
      motive (k + cost op + 1) (op :: tail) (.token read covered rest))
    {k : Nat} {code : List UInt8} (h : Budgeted P cost k code) : motive k code h := by
  induction k using Nat.strong_induction_on generalizing code with
  | _ k ih =>
    match k, code with
    | _, [] => exact done
    | 0, op :: tail =>
      have impossible := h
      rw [Budgeted] at impossible
      exact impossible.elim
    | k + 1, op :: tail =>
      cases read : Token.read op tail with
      | none => exact broken read
      | some pair =>
        have next := h
        rw [Budgeted] at next
        obtain ⟨covered, le, rest⟩ := next pair.1 pair.2 read
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' le
        rw [Nat.add_sub_cancel] at rest
        exact token read covered rest (ih j (by omega) rest)

/-- Every script has a bound if every opcode is covered. -/
theorem total (all : ∀ op, P op) (code : List UInt8) : ∃ k, Budgeted P cost k code := by
  induction size : code.length using Nat.strong_induction_on generalizing code with
  | _ n ih =>
    match code with
    | [] => exact ⟨0, .done⟩
    | op :: tail =>
      cases read : Token.read op tail with
      | none => exact ⟨0 + 1, .broken read⟩
      | some pair =>
        obtain ⟨t, after⟩ := pair
        obtain ⟨k, rest⟩ := ih after.length (size ▸ Token.read_progress read) after rfl
        exact ⟨_, .token read (all op) rest⟩

/-- More opcodes may be covered. -/
theorem mono {k : Nat} {code : List UInt8} (h : Budgeted P cost k code)
    (more : ∀ op, P op → Q op) : Budgeted Q cost k code := by
  induction h using rule with
  | done => exact .done
  | broken read => exact .broken read
  | token read covered _ ih => exact .token read (more _ covered) ih

/-- More requests are enough too. -/
theorem more {k : Nat} {code : List UInt8} (h : Budgeted P cost k code) :
    ∀ n, k ≤ n → Budgeted P cost n code := by
  induction h using rule with
  | done => exact fun _ _ => .done
  | broken read =>
    intro n le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos _) le)
    exact .broken read
  | @token k op _ _ _ read covered _ ih =>
    intro n le
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show k + cost op + 1 + j = k + j + cost op + 1 by omega]
    exact .token read covered (ih _ (Nat.le_add_right k j))

/-- If all opcodes have the same bound, the size of the script gives one for
the script. -/
theorem uniform {price : Nat} (all : ∀ op, P op) (code : List UInt8) :
    Budgeted P (fun _ => price) ((price + 1) * code.length) code := by
  induction size : code.length using Nat.strong_induction_on generalizing code with
  | _ n ih =>
    match code with
    | [] => exact .done
    | op :: tail =>
      obtain rfl : tail.length + 1 = n := size
      cases read : Token.read op tail with
      | none => exact .broken read
      | some pair =>
        obtain ⟨t, after⟩ := pair
        have short : after.length ≤ tail.length := Nat.le_of_lt_succ (Token.read_progress read)
        refine .more (.token read (all op) (ih _ (Nat.lt_succ_of_le short) after rfl)) _ ?_
        have := Nat.mul_le_mul_left (price + 1) short
        rw [Nat.mul_add_one]
        omega

end Budgeted

/-- 23 requests for each token are enough for the single-key templates. -/
theorem SimpleScript.budgeted {n : Nat} {code : List UInt8} (h : SimpleScript n code) :
    Budgeted SimpleOpcode (fun _ => 22) (23 * n) code := by
  induction h using SimpleScript.rule with
  | done => exact .done
  | @broken n _ _ read => exact .broken (k := 23 * n + 22) read
  | token read simple _ ih => exact .token read simple ih

end BtcLean.Impl.ISA.Spend
