import BtcLean.Impl.ISA.X86.VerifyNullHashComplete

/-!
  # Extending the hash trace after OP_0

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * A continuation preserves the same execution through all four scratch choices.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

variable {flags : Script.Flags} {m : Memory} {sig hash signature key : List UInt8}
  {P Q : State → State → State → State → Prop}

/-- Extending the continuation for each reached publication preserves
the original execution and the order of all four service choices. -/
theorem NullThroughHash.extend (h : NullThroughHash flags m sig hash key P)
    (step : ∀ s t u v back call done ripemd fourth fin result ended,
      NullAtHash flags m sig hash key s t u v →
      NullWriter hash key v back call →
      RipemdAt key call done ripemd → RipemdFinished key fourth ripemd fin result →
      NullDigested flags hash key s call result →
      NullPublished flags hash key s call result ended →
      P s call result ended → Q s call result ended) :
    NullThroughHash flags m sig hash key Q := by
  obtain ⟨s, t, u, v, back, call, path, writer, act⟩ := h
  refine ⟨s, t, u, v, back, call, path, writer, fun first => ?_⟩
  obtain ⟨out, fin, wrote, final, secondStep⟩ := act first
  refine ⟨out, fin, wrote, final, fun second => ?_⟩
  obtain ⟨done, ripemd, sha, entry, liveAt, ready, callAt, init, writing, thirdStep⟩ :=
    secondStep second
  refine ⟨done, ripemd, sha, entry, liveAt, ready, callAt, init, writing, fun third => ?_⟩
  obtain ⟨written, finish, response, last, fourthStep⟩ := thirdStep third
  refine ⟨written, finish, response, last, fun fourth => ?_⟩
  obtain ⟨result, ended, returned, digest, published, prior⟩ := fourthStep fourth
  exact ⟨result, ended, returned, digest, published,
    step _ _ _ _ _ _ _ _ _ _ _ _ path writer entry returned digest published prior⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
