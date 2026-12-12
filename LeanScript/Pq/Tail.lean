import LeanScript.Pq.Frag

/-!
  # The final fragment of a base-layer leaf

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  A base-layer leaf script ends in one fragment that consumes witness items
  and leaves one element, the script's result. A `Tail` is such a fragment
  with its proof against the base-layer interpreter. Like `Frag` it is a
  record, so another package can add one.

  The tails defined here:

  * `Tail.sig key`: `<key> OP_CHECKSIG`. It leaves `[1]` for an accepted
    non-empty signature item and the empty element for an empty item.
    `Tail.p521` and `Tail.shrincs` fix the key's length.
  * `Tail.lock csv n`: `<n> OP_CHECKSEQUENCEVERIFY` (`csv = true`) or
    `<n> OP_CHECKLOCKTIMEVERIFY`, with nothing after it. The opcode leaves
    its operand, so the result is the encoding of `n`, which is true
    exactly when `n` is not zero (`castToBool_encode_nat`). A leaf that
    ends this way with `n = 0` can never be spent.
  * `Tail.ofCond c`: any signature-free `.bool` condition of the consensus
    condition language, with its existing proof.

  Checked claims:
  * `lock_tail_run_eq_ok_iff`: every successful run of `<n> OP_CSV` or
    `<n> OP_CLTV` from a ready state pushed `n` and had the checker accept
    the lock time, and nothing else.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

/-- The final fragment of a base-layer leaf, with its proof. -/
structure Tail where
  /-- The tokens of the fragment. -/
  tokens : List Token
  /-- The witness items (top first) the fragment consumes under a spend, and
  the element it leaves. -/
  eval : Env → List (List UInt8) → List UInt8 → Prop
  /-- Stack elements needed above the starting depth while it runs. -/
  peak : Nat
  /-- Witness items on which the fragment leaves a true element, from
  material, if any. -/
  satisfy : Env → Material → Option (List (List UInt8))
  /-- The tokens are direct, and none is `OP_SUCCESSx` or
  `OP_CODESEPARATOR`. -/
  direct : ∀ t ∈ tokens,
    tokenIsDirect t = true ∧ isOpSuccess t.opcode = false ∧ t.opcode ≠ 0xab
  /-- On what the satisfier returns, the fragment leaves a true element. -/
  satisfy_sound : ∀ {env : Env} {m : Material} {w : List (List UInt8)},
    satisfy env m = some w → ∃ top, eval env w top ∧ castToBool top = true
  /-- Completeness of the run: from a ready state whose stack is items the
  fragment accepts above `rest`, with room for the peak and weight for the
  items, the tokens run and leave the result on `rest`, spending at most
  the items' byte length. -/
  run_complete : ∀ {ctx : Context} {s : ExecState} {w rest : List (List UInt8)}
    {top : List UInt8}, TapContext ctx → SigWeight (Env.tapscript ctx.checker) →
    eval (Env.tapscript ctx.checker) w top → Ready s → s.stack = w ++ rest →
    s.stack.length + s.altStack.length + peak ≤ 1000 →
    (weightOf w : Int) ≤ s.validationWeight →
    ∃ s', leafRunTokens ctx tokens s = .ok s' ∧ Frame s s' ∧ s'.stack = top :: rest ∧
      s.validationWeight ≤ s'.validationWeight + weightOf w
  /-- Soundness of the run: every successful run from a ready state consumed
  items the fragment accepts and left the result on the rest. -/
  run_sound : ∀ {ctx : Context} {s s' : ExecState}, TapContext ctx → Ready s →
    s.stack.length + s.altStack.length ≤ 1000 → leafRunTokens ctx tokens s = .ok s' →
    ∃ w rest top, s.stack = w ++ rest ∧ eval (Env.tapscript ctx.checker) w top ∧
      s'.stack = top :: rest ∧ Frame s s'

private theorem byte_cltv : Opcode.ofByte 0xb1 = .checkLockTimeVerify := rfl
private theorem byte_csv : Opcode.ofByte 0xb2 = .checkSequenceVerify := rfl

private theorem read_encode_nat {n : Nat} (hn : n < 2 ^ 31) :
    ScriptNum.read false 5 (ScriptNum.encode n) = some n :=
  ScriptNum.read_encode false (by
    have := ScriptNum.encode_length_le (n := n) (k := 4) (by simp; omega)
    omega)

private theorem execute_lock {ctx : Context} (hctx : TapContext ctx) {n : Nat}
    (hn : n < 2 ^ 31) {s : ExecState} (hstack : s.stack = ScriptNum.encode n :: s.stack.tail)
    (csv : Bool) :
    execute ctx [] 0 (Opcode.ofByte (if csv then 0xb2 else 0xb1)) s =
      if (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) then .ok s
      else .error .unsatisfiedLockTime := by
  cases csv
  · simp only [Bool.false_eq_true, ite_false, byte_cltv, execute, checkLockTimeVerify,
      hctx.2.1, Bool.not_true]
    rw [hstack]
    simp [read_encode_nat hn]
  · simp only [ite_true, byte_csv, execute, checkSequenceVerify, hctx.2.2, Bool.not_true]
    rw [hstack]
    have hb : n.testBit 31 = false := Nat.testBit_lt_two_pow hn
    simp [read_encode_nat hn, hb]

private theorem small_number_sigFree : ∀ n < 17,
    sigFreeOp (Opcode.ofByte (UInt8.ofNat (0x50 + n))) = true := by
  decide +kernel

/-- A minimal number push is signature-free. -/
theorem pushNum_sigFree {n : Nat} (hn : n < 2 ^ 31) :
    sigFreeOp (Opcode.ofByte (pushNum n).opcode) = true := by
  unfold pushNum
  split
  · rfl
  · split
    · exact small_number_sigFree n (by omega)
    · exact pushToken_sigFree (by
        have := ScriptNum.encode_length_le (n := n) (k := 4) (by simp; omega)
        omega)

/-- The encoding of a natural number is true exactly when the number is not
zero. -/
theorem castToBool_encode_nat (n : Nat) :
    castToBool (ScriptNum.encode (n : Int)) = decide (n ≠ 0) := by
  rw [ScriptNum.castToBool_eq_decide_decode_ne_zero, ScriptNum.decode_encode]
  simp

/-- Every successful run of `<n> OP_CHECKSEQUENCEVERIFY` (`csv = true`) or
`<n> OP_CHECKLOCKTIMEVERIFY` from a ready state, and nothing else: there was
room for the operand, the checker accepted the lock time, and the operand
stays on the stack. -/
theorem lock_tail_run_eq_ok_iff {ctx : Context} (hctx : TapContext ctx) {n : Nat}
    (hn : n < 2 ^ 31) (csv : Bool) {s s' : ExecState} (hs : Ready s) :
    leafRunTokens ctx [pushNum n, opToken (if csv then 0xb2 else 0xb1)] s = .ok s' ↔
      s.stack.length + s.altStack.length + 1 ≤ 1000 ∧
        (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) = true ∧
        s' = { s with stack := ScriptNum.encode n :: s.stack,
                      opcodePosition := s.opcodePosition + 2 } := by
  have hv := hctx.1
  have hdis : (Opcode.ofByte (pushNum n).opcode).isDisabled = false := by
    have := pushNum_plain hn
    simp only [tokenIsPlain, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.2
  have hA : leafStep ctx (pushNum n) 0 s = checkStackSize (push (ScriptNum.encode n) s) :=
    leafStep_of_execute hv hs.1 (by have := pushNum_data_length hn; omega) hdis
      (pushNum_sigFree hn) (execute_pushNum ctx 0 hn s)
  have hB : leafStep ctx (opToken (if csv then 0xb2 else 0xb1)) 0
        { push (ScriptNum.encode n) s with
          opcodePosition := (push (ScriptNum.encode n) s).opcodePosition + 1 } =
      (if (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) then
          .ok { push (ScriptNum.encode n) s with
            opcodePosition := (push (ScriptNum.encode n) s).opcodePosition + 1 }
        else .error .unsatisfiedLockTime) >>= checkStackSize := by
    rw [leafStep_eq_step (by cases csv <;> rfl),
      step_tapscript_exec hv (by exact hs.1) (by simp) (by cases csv <;> rfl),
      execute_lock hctx hn (by rfl) csv]
  rw [leafRunTokens_cons, hA, bind_eq_ok]
  constructor
  · rintro ⟨s₁, h₁, h⟩
    obtain ⟨rfl, hr⟩ := checkStackSize_eq_ok h₁
    simp only [push, List.length_cons] at hr
    rw [leafRunTokens_singleton, hB] at h
    by_cases hok : (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) =
        true
    · simp only [hok, ite_true, bind, Except.bind] at h
      obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h
      exact ⟨by omega, hok, rfl⟩
    · simp [hok, bind, Except.bind] at h
  · rintro ⟨hroom, hok, rfl⟩
    refine ⟨_, checkStackSize_of_le (by simp [push]; omega), ?_⟩
    rw [leafRunTokens_singleton, hB]
    simp only [hok, ite_true, bind, Except.bind]
    exact checkStackSize_of_le (by simp [push]; omega)

namespace Tail

/-- `<key> OP_CHECKSIG` for a non-empty key of at most 75 bytes: one
signature item, leaving `[1]` when it is non-empty and accepted under the
key, and the empty element when it is empty. -/
def sig (key : List UInt8) (hkey : key.length ≤ 75) (hne : key ≠ []) : Tail where
  tokens := [pushToken key, sigToken false]
  eval env w top := ∃ item, w = [item] ∧
    ((item = [] ∧ top = []) ∨ (item ≠ [] ∧ env.sigOk item key = true ∧ top = [1]))
  peak := 1
  satisfy env m :=
    (m.signature key).bind fun item =>
      if item ≠ [] ∧ env.sigOk item key = true then some [item] else none
  direct := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact direct_of_plain (pushToken_plain hkey)
    · exact sigToken_direct false
  satisfy_sound := by
    intro env m w h
    cases hsig : m.signature key with
    | none => simp [hsig] at h
    | some item =>
      simp only [hsig, Option.bind_some] at h
      split at h
      · rename_i hok
        cases h
        exact ⟨[1], ⟨item, rfl, .inr ⟨hok.1, hok.2, rfl⟩⟩, by decide⟩
      · cases h
  run_complete := by
    rintro ctx s w rest top hctx hweight ⟨item, rfl, h⟩ hs hstack hroom hw
    simp only [weightOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] at hw
    rcases h with ⟨rfl, rfl⟩ | ⟨hitem, hok, rfl⟩
    · exact ⟨_, (sig_run_eq_ok_iff hctx hkey hne false hs).mpr
        ⟨[], rest, hstack, hroom, .inl ⟨rfl, rfl, rfl⟩⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp⟩
    · have h50 := hweight _ _ hok
      refine ⟨_, (sig_run_eq_ok_iff hctx hkey hne false hs).mpr
        ⟨item, rest, hstack, hroom, .inr ⟨hitem, by omega,
          Env.tapscript_sigOk_eq_true.mp hok, rfl⟩⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
      simp only [weightOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  run_sound := by
    intro ctx s s' hctx hs _ h
    obtain ⟨item, rest, hstack, -, h⟩ := (sig_run_eq_ok_iff hctx hkey hne false hs).mp h
    rcases h with ⟨rfl, -, rfl⟩ | ⟨hitem, -, hok, rfl⟩
    · exact ⟨[[]], rest, [], hstack, ⟨[], rfl, .inl ⟨rfl, rfl⟩⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨[item], rest, [1], hstack,
        ⟨item, rfl, .inr ⟨hitem, Env.tapscript_sigOk_eq_true.mpr hok, rfl⟩⟩, rfl,
        ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `<key> OP_CHECKSIG` for a 66-byte P-521 key. -/
def p521 (key : List UInt8) (hkey : key.length = 66) : Tail :=
  sig key (by omega) (by rintro rfl; simp at hkey)

/-- `<key> OP_CHECKSIG` for a 48-byte SHRINCS key. In an ECC leaf a
non-empty signature item always fails, since SHRINCS is not a key type
there. -/
def shrincs (key : List UInt8) (hkey : key.length = 48) : Tail :=
  sig key (by omega) (by rintro rfl; simp at hkey)

/-- `<n> OP_CHECKSEQUENCEVERIFY` (`csv = true`) or
`<n> OP_CHECKLOCKTIMEVERIFY` as the end of a script, for `n < 2 ^ 31`: no
witness item, the spend satisfies the lock time, and the result is the
encoding of `n`. -/
def lock (csv : Bool) (n : Nat) (hn : n < 2 ^ 31) : Tail where
  tokens := [pushNum n, opToken (if csv then 0xb2 else 0xb1)]
  eval env w top := w = [] ∧ top = ScriptNum.encode n ∧
    (if csv then env.sequenceOk n else env.lockTimeOk n) = true
  peak := 1
  satisfy env _ :=
    if (if csv then env.sequenceOk n else env.lockTimeOk n) = true ∧ n ≠ 0 then some [] else none
  direct := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact direct_of_plain (pushNum_plain hn)
    · cases csv <;> decide
  satisfy_sound := by
    intro env m w h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hok, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl, hok.1⟩, by rw [castToBool_encode_nat]; simpa using hok.2⟩
  run_complete := by
    rintro ctx s w rest top hctx - ⟨rfl, rfl, hok⟩ hs hstack hroom -
    simp only [List.nil_append] at hstack
    refine ⟨_, (lock_tail_run_eq_ok_iff hctx hn csv hs).mpr ⟨hroom, ?_, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, by rw [hstack], by simp⟩
    cases csv <;> exact hok
  run_sound := by
    intro ctx s s' hctx hs _ h
    obtain ⟨-, hok, rfl⟩ := (lock_tail_run_eq_ok_iff hctx hn csv hs).mp h
    refine ⟨[], s.stack, _, rfl, ⟨rfl, rfl, ?_⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    cases csv <;> exact hok

/-- Any signature-free, well-formed `.bool` condition of the consensus
condition language, evaluated under the muted answers of the spend. -/
def ofCond (c : Cond Prim .bool) (hwf : Cond.wellFormed Prim.spec .tapscript c = true)
    (hfree : SigFree (Cond.tokens Prim.spec .tapscript c)) : Tail where
  tokens := Cond.tokens Prim.spec .tapscript c
  eval env w top := ∃ v, Cond.Eval Prim.spec (muteEnv env) c w v ∧ top = encodeBool v
  peak := Cond.peak Prim.spec c
  satisfy env m := Cond.satisfy Prim.spec (muteEnv env) m c
  direct := Cond.tokens_direct Prim.spec c hwf
  satisfy_sound := fun h =>
    ⟨[1], ⟨true, Cond.satisfy_sound Prim.spec _ _ c h, rfl⟩, by decide⟩
  run_complete := by
    rintro ctx s w rest top hctx - ⟨v, hev, rfl⟩ hs hstack hroom hw
    obtain ⟨s', hrun, hframe, hst, hweight⟩ :=
      Cond.run_complete Prim.spec (tapContext_mute hctx)
        (signatureSize_muteEnv (Env.tapscript ctx.checker)) c hwf hev hs hstack hroom hw
    rw [runTokens_mute ctx hfree, ← leafRunTokens_eq_runTokens ctx hfree] at hrun
    exact ⟨s', hrun, hframe, by simpa [Out.push] using hst, hweight⟩
  run_sound := by
    intro ctx s s' hctx hs hroom h
    rw [leafRunTokens_eq_runTokens ctx hfree, ← runTokens_mute ctx hfree] at h
    obtain ⟨w, rest, v, hstack, hev, hst, hframe, -⟩ :=
      Cond.run_sound Prim.spec (tapContext_mute hctx) c hwf hs hroom h
    exact ⟨w, rest, encodeBool v, hstack, ⟨v, hev, rfl⟩, by simpa [Out.push] using hst, hframe⟩

end Tail

end LeanScript.Pq
