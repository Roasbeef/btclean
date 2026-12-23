import BtcLean.Impl.ISA.X86.EngineCandidateAccess

/-!
  # Runtime support at the x86-64 push-only call depth

  The parser and scanner call the same tokenizer. Their receiver and
  saved link locations differ. The linked images and opcode names
  survive at both addresses.

  Checked claims:
  * The scanner's nested tokenizer may construct an error and return
    through both helpers without losing a live caller byte.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer TokenizerImages SpendImages Spend Spend.Malformed NewEngine
open RV64 (Span)
open RV64.EngineWitness (Segment old live high separate interval)

set_option maxRecDepth 65536

private theorem away {a : Word} {n : Nat}
    (ok : 0x9000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4050000) :
    (Next.writes (Scan.frame old - 8) (Scan.frame old + 8)).Away a n := by
  exact ⟨separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1)),
    separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1)),
    separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1))⟩

/-- The scanner reuses the mapped tokenizer and both helpers with
the frame and receiver supplied by the push-only call. -/
theorem pushErrorImage {m : Memory}
    (err : ErrorImage permissions live protect m old)
    (helpers : WitnessImage permissions live m old) :
    PushErrorImage permissions live protect m old := by
  have orig := err.support.layout
  have access (op : UInt8) : Next.ErrorAccess permissions (Scan.frame old - 8) op := by
    have a := err.support.access op
    exact ⟨a.name, a.len, writable (by decide) (by decide),
      readable (by decide), writable (by decide) (by decide), readable (by decide)⟩
  have layout : Next.ErrorLayout protect (Next.ErrorReadable permissions) m
      (Scan.frame old - 8) (Scan.frame old + 8) :=
    ⟨⟨orig.code.1, orig.code.2.1, away (by decide)⟩,
      ⟨orig.concat.1, orig.concat.2.1, away (by decide)⟩,
      ⟨orig.box.1, orig.box.2.1, away (by decide)⟩,
      orig.names, orig.table,
      separate (by decide) (by decide) (by decide), orig.data,
      separate (by decide) (by decide) (by decide), below (by decide),
      below (by decide), separate (by decide) (by decide) (by decide),
      below (by decide), below (by decide), below (by decide),
      below (by decide),
      readable (by decide), below (by decide), away (by decide)⟩
  have kept : ∀ a, live a → protect a := fun _ h => .inl (h.1.trans (by decide))
  exact ⟨⟨layout, access, err.support.concat, err.support.box,
    below (by decide), below (by decide)⟩,
    ⟨err.concat, separate (by decide) (by decide) (by decide)⟩,
    helpers.box.2.2, helpers.table, kept⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Candidate
