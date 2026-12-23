import BtcLean.Impl.ISA.RV64.EngineCandidateAccess

/-!
  # Runtime support at the RV64 push-only call depth

  The parser and scanner call the same tokenizer. Their receiver and
  saved link locations differ. The linked images and opcode names
  survive at both addresses.

  Checked claims:
  * The scanner's nested tokenizer may construct an error and return
    through both helpers without losing a live caller byte.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer TokenizerImages SpendImages Spend Spend.Malformed NewEngine

set_option maxRecDepth 65536

private theorem away {a : Word} {n : Nat}
    (ok : 0x9000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4050000) :
    (Next.writes (pushStack old) (pushStack old + 16)).Away a n := by
  exact ⟨separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1)),
    separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1)),
    separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1))⟩

/-- The scanner reuses the mapped tokenizer and both helpers with
the frame and receiver supplied by the push-only call. -/
theorem pushErrorImage {m : Memory} {len : Nat} (small : len ≤ 10000)
    (err : ErrorImage permissions live protect m old)
    (helpers : BuildWitness.Image permissions live m old) :
    PushErrorImage permissions live protect m old 0xc000 len := by
  have orig := err.support.layout
  have access (op : UInt8) : Next.ErrorAccess permissions (pushStack old) op := by
    have a := err.support.access op
    exact ⟨a.name, a.len, writable (by decide) (by decide),
      ⟨by decide, readable (by decide)⟩, a.toString, a.toBox⟩
  have layout : Next.ErrorLayout protect permissions.readable m
      (pushStack old) (pushStack old + 16) :=
    ⟨⟨orig.code.1, orig.code.2.1, away (by decide)⟩,
      ⟨orig.toString.1, orig.toString.2.1, away (by decide)⟩,
      ⟨orig.toBox.1, orig.toBox.2.1, away (by decide)⟩,
      ⟨orig.concat.1, orig.concat.2.1, away (by decide)⟩,
      ⟨orig.box.1, orig.box.2.1, away (by decide)⟩,
      orig.names, orig.table,
      separate (by decide) (by decide) (by decide), orig.data,
      separate (by decide) (by decide) (by decide), below (by decide),
      below (by decide), below (by decide), below (by decide),
      readable (by decide), below (by decide), away (by decide)⟩
  have kept : ∀ a, live a → protect a := fun _ h => .inl (h.1.trans (by decide))
  have script : Span protect 0xc000 len :=
    below (by change 49152 + len ≤ 67436544; omega)
  exact ⟨⟨layout, access, err.support.concat, err.support.box,
    below (by decide), separate (by decide) (by decide) (by decide),
    script, below (by decide), below (by decide)⟩,
    ⟨err.toString, separate (by decide) (by decide) (by decide)⟩, helpers.jump,
    ⟨err.concat, separate (by decide) (by decide) (by decide)⟩,
    helpers.box.2.2, helpers.table, kept⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.Candidate
