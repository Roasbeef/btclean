import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashComplete

/-!
  # Extending the hash trace after the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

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

variable {flags : Script.Flags} {m : Memory} {sig hash signature : List UInt8}
  {P Q : State → State → State → State → Prop}

/-- Extending the continuation for each reached publication preserves
the original execution and the order of all four service choices. -/
theorem ZeroKeyThroughHash.extend (h : ZeroKeyThroughHash flags m sig hash signature P)
    (step : ∀ s t u v back call done ripemd fourth fin result ended,
      ZeroKeyAtHash flags m sig hash signature s t u v →
      ZeroKeyWriter hash signature v back call →
      RipemdAt [] call done ripemd → RipemdFinished [] fourth ripemd fin result →
      ZeroKeyDigested flags hash signature s call result →
      ZeroKeyPublished flags hash signature s call result ended →
      P s call result ended → Q s call result ended) :
    ZeroKeyThroughHash flags m sig hash signature Q := by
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
