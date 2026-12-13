import LeanScript.Pq.Frag

/-!
  # A hash lock with no size check

  `Frag.hashVerify fn digest` is `fn <digest> OP_EQUALVERIFY`: it consumes
  one witness item and accepts it exactly when it hashes to the digest. It
  does not check the item's size, unlike the hash lock of `LeanScript/Std`
  (`OP_SIZE <32> OP_EQUALVERIFY …`), so the item may be of any length the
  interpreter lets onto the stack. The revocation leaves of the channel
  scripts use this form.

  Checked claims:
  * `hash_run_eq_ok_iff`: every successful run of the three tokens from a
    ready state popped an item hashing to the digest, and nothing else.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

private theorem byte_equalVerify : Opcode.ofByte 0x88 = .equal true := rfl

private theorem execute_hash (ctx : Context) (fn : HashFn) (s : ExecState) :
    execute ctx [] 0 (Opcode.ofByte fn.opcode) s = hashTop fn.apply s := by
  cases fn <;> rfl

private theorem hash_notDisabled (fn : HashFn) :
    (Opcode.ofByte (opToken fn.opcode).opcode).isDisabled = false := by
  cases fn <;> rfl

private theorem hash_sigFree (fn : HashFn) :
    sigFreeOp (Opcode.ofByte (opToken fn.opcode).opcode) = true := by
  cases fn <;> rfl

private theorem hash_direct (fn : HashFn) :
    tokenIsDirect (opToken fn.opcode) = true ∧ isOpSuccess (opToken fn.opcode).opcode = false ∧
      (opToken fn.opcode).opcode ≠ 0xab := by
  cases fn <;> decide

/-- Every successful run of `fn <digest> OP_EQUALVERIFY` from a ready state,
and nothing else: the top item hashes to the digest and is popped. -/
theorem hash_run_eq_ok_iff {ctx : Context} (hctx : TapContext ctx) (fn : HashFn)
    {digest : List UInt8} (hdig : digest.length ≤ 75) {s s' : ExecState} (hs : Ready s) :
    leafRunTokens ctx [opToken fn.opcode, pushToken digest, opToken 0x88] s = .ok s' ↔
      ∃ x rest, s.stack = x :: rest ∧ s.stack.length + s.altStack.length + 1 ≤ 1000 ∧
        fn.apply x = digest ∧
        s' = { s with stack := rest, opcodePosition := s.opcodePosition + 3 } := by
  have hv := hctx.1
  have hA : ∀ s₀ : ExecState, s₀.conditions.all id = true →
      leafStep ctx (opToken fn.opcode) 0 s₀ = hashTop fn.apply s₀ >>= checkStackSize := by
    intro s₀ hexec
    rw [leafStep_eq_step (isKeyedSigOp_of_sigFreeOp (hash_sigFree fn)),
      step_tapscript_exec hv hexec (by simp) (hash_notDisabled fn), execute_hash]
  have hB : ∀ s₀ : ExecState, s₀.conditions.all id = true →
      leafStep ctx (pushToken digest) 0 s₀ = checkStackSize (push digest s₀) :=
    fun s₀ hexec => leafStep_of_execute hv hexec (by simp [pushToken]; omega)
      (pushToken_notDisabled hdig) (pushToken_sigFree hdig) (execute_pushToken ctx 0 hdig s₀)
  have hC : ∀ s₀ : ExecState, s₀.conditions.all id = true →
      leafStep ctx (opToken 0x88) 0 s₀ = equal true s₀ >>= checkStackSize := by
    intro s₀ hexec
    rw [leafStep_eq_step (by rfl), step_tapscript_exec hv hexec (by simp) (by rfl)]
    rfl
  constructor
  · intro h
    rw [leafRunTokens_cons, bind_eq_ok] at h
    obtain ⟨s₁, h₁, h⟩ := h
    rw [hA _ hs.1] at h₁
    cases hstack : s.stack with
    | nil => simp [hashTop, hstack, bind, Except.bind] at h₁
    | cons x rest =>
      simp only [hashTop, hstack, bind, Except.bind] at h₁
      obtain ⟨rfl, hr₁⟩ := checkStackSize_eq_ok h₁
      rw [leafRunTokens_cons, bind_eq_ok] at h
      obtain ⟨s₂, h₂, h⟩ := h
      rw [hB _ (by exact hs.1)] at h₂
      obtain ⟨rfl, hr₂⟩ := checkStackSize_eq_ok h₂
      rw [leafRunTokens_singleton, hC _ (by exact hs.1)] at h
      by_cases heq : fn.apply x = digest
      · simp only [equal, push, heq, ite_true, bind, Except.bind] at h
        obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h
        simp only [push, List.length_cons] at hr₂
        exact ⟨x, rest, rfl, by simp only [List.length_cons]; omega, heq, rfl⟩
      · simp [equal, push, heq, bind, Except.bind] at h
  · rintro ⟨x, rest, hstack, hroom, hx, rfl⟩
    have hlen := congrArg List.length hstack
    simp only [List.length_cons] at hlen
    rw [leafRunTokens_cons, bind_eq_ok]
    refine ⟨{ s with stack := fn.apply x :: rest, opcodePosition := s.opcodePosition + 1 }, ?_, ?_⟩
    · rw [hA _ hs.1]
      simp only [hashTop, hstack, bind, Except.bind]
      exact checkStackSize_of_le (by simp; omega)
    rw [leafRunTokens_cons, bind_eq_ok]
    refine ⟨{ s with stack := digest :: fn.apply x :: rest,
                     opcodePosition := s.opcodePosition + 2 }, ?_, ?_⟩
    · rw [hB _ (by exact hs.1)]
      exact checkStackSize_of_le (by simp [push]; omega)
    · rw [leafRunTokens_singleton, hC _ (by exact hs.1)]
      simp only [equal, hx, ite_true, bind, Except.bind]
      exact checkStackSize_of_le (by simp; omega)

namespace Frag

/-- `fn <digest> OP_EQUALVERIFY`: one item that hashes to the digest, of any
size. -/
def hashVerify (fn : HashFn) (digest : List UInt8) (hdig : digest.length ≤ 75) : Frag where
  tokens := [opToken fn.opcode, pushToken digest, opToken 0x88]
  eval _ w := ∃ x, w = [x] ∧ fn.apply x = digest
  peak := 1
  satisfy _ m := (m.preimages.find? fun x => fn.apply x == digest).map fun x => [x]
  direct := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hash_direct fn
    · exact direct_of_plain (pushToken_plain hdig)
    · decide
  satisfy_sound := by
    intro env m w h
    cases hf : m.preimages.find? fun x => fn.apply x == digest with
    | none => simp [hf] at h
    | some x =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨x, rfl, by simpa using List.find?_some hf⟩
  run_complete := by
    rintro ctx s w rest hctx - ⟨x, rfl, hx⟩ hs hstack hroom -
    exact ⟨_, (hash_run_eq_ok_iff hctx fn hdig hs).mpr ⟨x, rest, hstack, hroom, hx, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp⟩
  run_sound := by
    intro ctx s s' hctx hs _ h
    obtain ⟨x, rest, hstack, -, hx, rfl⟩ := (hash_run_eq_ok_iff hctx fn hdig hs).mp h
    exact ⟨[x], rest, hstack, ⟨x, rfl, hx⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

end Frag

end LeanScript.Pq
