import BtcLean.Impl.ISA.X86.VerifySavedPairMethodRegularWeight

/-!
  # One continuation for the two flagged digest paths

  A regular signing method uses the original writer, and the short
  SINGLE branch returns directly. Keep both paths and every admitted
  reply when continuing from the restored checker.

  Checked claims:
  * Either digest path can continue without selecting a preferred service reply.
  * Every scratch choice gives an actual digest return with its preceding path.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {size : hash.length = 20}

/-- The complete path to a returned digest, retaining the serializer
and service responses exactly when the selected method uses them. -/
structure DigestResult (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (ptr address : Word) (method : UInt8)
    (size : hash.length = 20) (w : LegacyScratch) (origin target u t d r y : State) : Prop where
  /-- The actual epilogue restores the checker for the original selected input. -/
  returned : MethodDigest flags tx i coin hash signature key ptr address method
    origin target u t d r y
  /-- The selected branch connects the reached decision to the start of the epilogue. -/
  path : if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
      r = d ∧ Returns permissions t (· = y)
    else
      ∃ ctor back call v message, MethodRegular flags tx i coin hash signature key ptr address
        method size w origin target u t d ctor back call v message r y

/-- The same selected method and hash entry reach the continuation
on each branch. The regular branch quantifies over all writer scratch
choices and every permitted first reply to the same version request. -/
def ThroughDigest (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (ptr address : Word) (size : hash.length = 20)
    (origin target u : State) (next : UInt8 → State → State → State → State → Prop) : Prop :=
  ∃ method t d, signature.getLast? = some method ∧
    MethodDecision flags tx i coin hash signature key ptr address method origin target u t d ∧
    if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
      ∃ y, MethodDigest flags tx i coin hash signature key ptr address method
        origin target u t d d y ∧ next method t d d y
    else
      ∃ ctor back call, ModeVersion method d ctor back call ∧
        ∀ w : LegacyScratch, (∃ v, writeReply w.version call = some v) ∧
          ∀ v, writeReply w.version call = some v → ∃ message r y,
            MethodRegular flags tx i coin hash signature key ptr address method
              size w origin target u t d ctor back call v message r y ∧
            next method t d r y

variable {p q : UInt8 → State → State → State → State → Prop}

/-- Extending a digest return preserves the branch, original caller
and all admitted version and writer replies. -/
theorem ThroughDigest.extend
    (h : ThroughDigest flags tx i coin hash signature key ptr address size origin target u p)
    (after : ∀ {method t d r y}, MethodDigest flags tx i coin hash signature key ptr address
      method origin target u t d r y → p method t d r y → q method t d r y) :
    ThroughDigest flags tx i coin hash signature key ptr address size origin target u q := by
  obtain ⟨method, t, d, last, decision, path⟩ := h
  refine ⟨method, t, d, last, decision, ?_⟩
  split at path
  · rename_i short
    rw [ite_eq_left short]
    obtain ⟨y, ret, more⟩ := path
    exact ⟨y, ret, after ret more⟩
  rename_i regular
  rw [ite_eq_right regular]
  obtain ⟨ctor, back, call, entered, all⟩ := path
  refine ⟨ctor, back, call, entered, ?_⟩
  intro w
  obtain ⟨response, run⟩ := all w
  refine ⟨response, ?_⟩
  intro v reply
  obtain ⟨message, r, y, done, more⟩ := run v reply
  exact ⟨message, r, y, done, after done.resume more⟩

/-- Every scratch choice supplies a complete reached digest return
with the path to its epilogue and the same selected final byte. -/
theorem ThroughDigest.reached
    (h : ThroughDigest flags tx i coin hash signature key ptr address size origin target u p)
    (w : LegacyScratch) :
    ∃ method t d r y, signature.getLast? = some method ∧
      DigestResult flags tx i coin hash signature key ptr address method size w
        origin target u t d r y ∧ p method t d r y := by
  obtain ⟨method, t, d, last, _, path⟩ := h
  split at path
  · rename_i short
    obtain ⟨y, ret, more⟩ := path
    refine ⟨method, t, d, d, y, last, ⟨ret, ?_⟩, more⟩
    rw [ite_eq_left short]
    exact ⟨rfl, ret.returns.2⟩
  rename_i regular
  obtain ⟨ctor, back, call, _, all⟩ := path
  obtain ⟨⟨v, reply⟩, run⟩ := all w
  obtain ⟨message, r, y, done, more⟩ := run v reply
  refine ⟨method, t, d, r, y, last, ⟨done.resume, ?_⟩, more⟩
  rw [ite_eq_right regular]
  exact ⟨ctor, back, call, v, message, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
