import LeanScript.Pq.Leaf

/-!
  # Lock-time and sized hash-lock fragments

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  The fragments of a base-layer leaf that are conditions of the consensus
  condition language (`LeanScript/Std`), each built with `Frag.ofCond` or
  `Tail.ofCond` so that it carries the existing proof of the condition:

  * `Frag.lock csv n`: `<n> OP_CHECKSEQUENCEVERIFY OP_DROP` (`csv = true`)
    or `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP`, the conditions `older n` and
    `after n`. As the end of a script the same check is `Tail.lock`, which
    has no `OP_DROP`.
  * `Frag.hashLock fn digest`:
    `OP_SIZE <32> OP_EQUALVERIFY fn <digest> OP_EQUAL OP_VERIFY`, a hash
    lock on a 32-byte preimage.
  * `Tail.hashLock fn digest`: the same without the `OP_VERIFY`, as the end
    of a script.

  `Frag.hashVerify` (`LeanScript/Pq/HashFrag.lean`) is the hash lock with no
  size check.

  Checked claims:
  * `Leaf.eval_lock_cons`, `Leaf.eval_hashLock_cons`,
    `Leaf.eval_hashLock_nil`: what a leaf that starts with, or is, one of
    these fragments means.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

/-- The lock-time condition: `older n` (`csv = true`) or `after n`. -/
def lockCond (csv : Bool) (n : Nat) : Cond Prim .verify :=
  .prim (if csv then .older n else .after n)

private theorem lockCond_wellFormed (csv : Bool) {n : Nat} (hn : n < 2 ^ 31) :
    Cond.wellFormed Prim.spec .tapscript (lockCond csv n) = true := by
  cases csv <;> exact decide_eq_true hn

private theorem lockCond_sigFree (csv : Bool) {n : Nat} (hn : n < 2 ^ 31) :
    SigFree (Cond.tokens Prim.spec .tapscript (lockCond csv n)) := by
  intro t ht
  cases csv <;>
  · simp only [lockCond, Cond.tokens, Prim.spec, Prim.tokens, Bool.false_eq_true, ite_false,
      ite_true, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pushNum_sigFree hn
    · rfl
    · rfl

private theorem hashCond_wellFormed {fn : HashFn} {digest : List UInt8}
    (hlen : digest.length = fn.digestLength) :
    Cond.wellFormed Prim.spec .tapscript (Cond.prim (Prim.hash fn digest)) = true := by
  simp [Cond.wellFormed, Prim.spec, Prim.wellFormed, hlen]

private theorem hashCond_sigFree (fn : HashFn) {digest : List UInt8}
    (hlen : digest.length = fn.digestLength) :
    SigFree (Cond.tokens Prim.spec .tapscript (Cond.prim (Prim.hash fn digest))) := by
  have hd : digest.length ≤ 75 := by rw [hlen]; cases fn <;> decide
  intro t ht
  simp only [Cond.tokens, Prim.spec, Prim.tokens, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact pushToken_sigFree (by decide)
  · rfl
  · cases fn <;> rfl
  · exact pushToken_sigFree hd
  · rfl

namespace Frag

/-- `<n> OP_CHECKSEQUENCEVERIFY OP_DROP` (`csv = true`) or
`<n> OP_CHECKLOCKTIMEVERIFY OP_DROP` for `n < 2 ^ 31`: no witness item, and
the spend satisfies the lock time. -/
def lock (csv : Bool) (n : Nat) (hn : n < 2 ^ 31) : Frag :=
  ofCond (lockCond csv n) (lockCond_wellFormed csv hn) (lockCond_sigFree csv hn)

/-- `OP_SIZE <32> OP_EQUALVERIFY fn <digest> OP_EQUAL OP_VERIFY`: one
32-byte item that hashes to the digest. -/
def hashLock (fn : HashFn) (digest : List UInt8) (hlen : digest.length = fn.digestLength) :
    Frag :=
  ofCond (.verify (.prim (.hash fn digest))) (hashCond_wellFormed hlen) (by
    intro t ht
    simp only [Cond.tokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl
    · exact hashCond_sigFree fn hlen t ht
    · rfl)

end Frag

namespace Tail

/-- `OP_SIZE <32> OP_EQUALVERIFY fn <digest> OP_EQUAL` as the end of a
script: one 32-byte item, leaving true exactly when it hashes to the
digest. -/
def hashLock (fn : HashFn) (digest : List UInt8) (hlen : digest.length = fn.digestLength) :
    Tail :=
  ofCond (.prim (.hash fn digest)) (hashCond_wellFormed hlen) (hashCond_sigFree fn hlen)

end Tail

namespace Leaf

/-- A leaf that starts with a lock-time check followed by `OP_DROP` holds
exactly when the spend satisfies the lock time and the rest of the leaf
holds on the same items. -/
theorem eval_lock_cons {kind : LeafKind} {csv : Bool} {n : Nat} {hn : n < 2 ^ 31}
    {fs : List Frag} {t : Tail} {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind (Frag.lock csv n hn :: fs) t).Eval env w ↔
      (if csv then env.sequenceOk n else env.lockTimeOk n) = true ∧
        (Leaf.mk kind fs t).Eval env w := by
  rw [eval_cons]
  constructor
  · rintro ⟨wf, wr, rfl, hf, hr⟩
    cases csv
    · obtain ⟨rfl, hok, -⟩ : wf = [] ∧ env.lockTimeOk n = true ∧ true = true := hf
      exact ⟨hok, hr⟩
    · obtain ⟨rfl, hok, -⟩ : wf = [] ∧ env.sequenceOk n = true ∧ true = true := hf
      exact ⟨hok, hr⟩
  · rintro ⟨hok, hr⟩
    refine ⟨[], w, rfl, ?_, hr⟩
    cases csv
    · exact (⟨rfl, hok, rfl⟩ : ([] : List (List UInt8)) = [] ∧ env.lockTimeOk n = true ∧ _)
    · exact (⟨rfl, hok, rfl⟩ : ([] : List (List UInt8)) = [] ∧ env.sequenceOk n = true ∧ _)

/-- A leaf that starts with a sized hash lock holds exactly when the top
item is 32 bytes and hashes to the digest and the rest of the leaf holds on
the remaining items. -/
theorem eval_hashLock_cons {kind : LeafKind} {fn : HashFn} {digest : List UInt8}
    {hlen : digest.length = fn.digestLength} {fs : List Frag} {t : Tail} {env : Env}
    {w : List (List UInt8)} :
    (Leaf.mk kind (Frag.hashLock fn digest hlen :: fs) t).Eval env w ↔
      ∃ x wr, w = x :: wr ∧ x.length = 32 ∧ fn.apply x = digest ∧
        (Leaf.mk kind fs t).Eval env wr := by
  rw [eval_cons]
  constructor
  · rintro ⟨_, wr, rfl, ⟨⟨x, rfl, hx, hv⟩, -⟩, hr⟩
    exact ⟨x, wr, rfl, hx, by simpa using hv, hr⟩
  · rintro ⟨x, wr, rfl, hx, hd, hr⟩
    exact ⟨[x], wr, rfl, ⟨⟨x, rfl, hx, by simpa using hd⟩, rfl⟩, hr⟩

/-- A leaf that is only a sized hash lock holds exactly on one 32-byte item
that hashes to the digest. -/
theorem eval_hashLock_nil {kind : LeafKind} {fn : HashFn} {digest : List UInt8}
    {hlen : digest.length = fn.digestLength} {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind [] (Tail.hashLock fn digest hlen)).Eval env w ↔
      ∃ x, w = [x] ∧ x.length = 32 ∧ fn.apply x = digest := by
  rw [eval_nil]
  constructor
  · rintro ⟨top, ⟨v, ⟨x, rfl, hx, rfl⟩, rfl⟩, ht⟩
    refine ⟨x, rfl, hx, ?_⟩
    by_contra hne
    simp [hne, encodeBool, castToBool] at ht
  · rintro ⟨x, rfl, hx, hd⟩
    exact ⟨[1], ⟨true, ⟨x, rfl, hx, by simpa using hd⟩, rfl⟩, by decide⟩

end Leaf

end LeanScript.Pq
