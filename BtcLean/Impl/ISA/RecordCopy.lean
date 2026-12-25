import BtcLean.Impl.ISA.Direct

/-!
  # A copy of a record inside a stack frame

  btcd's signature opcode moves the 36 words of a verifier record from one part
  of its frame to another. The loops of both architectures copy the words in the
  order of their addresses.

  Checked claims:
  * One more word continues a copy if the other words of both records stay the
    same.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The first `k` words of `m` at offset `dst` are those that `m0` has at offset
`src`. The source has 36 words and is still the same. -/
structure Copied (sp : Word) (src dst : Nat) (m0 m : Memory) (k : Nat) : Prop where
  /-- The copied words. -/
  done : ∀ i < k, readLE m (sp + word (dst + 8 * i)) 8 = readLE m0 (sp + word (src + 8 * i)) 8
  /-- The source. -/
  still : ∀ i < 36, readLE m (sp + word (src + 8 * i)) 8 = readLE m0 (sp + word (src + 8 * i)) 8

variable {sp : Word} {src dst k top : Nat} {m m0 heap : Memory}

/-- Nothing is copied at first. -/
theorem Copied.zero : Copied sp src dst m0 m0 0 := ⟨fun _ no => by omega, fun _ _ => rfl⟩

/-- A step that writes the next word and keeps the others. -/
theorem Copied.next (c : Copied sp src dst m0 m k)
    (bound : k < 36 ∧ src + 288 ≤ top ∧ dst + 288 ≤ top ∧ (src + 288 ≤ dst ∨ dst + 288 ≤ src))
    (keep : ∀ off, (off + 8 ≤ dst + 8 * k ∨ dst + 8 * k + 8 ≤ off) → off + 8 ≤ top →
      readLE heap (sp + word off) 8 = readLE m (sp + word off) 8)
    (new : readLE heap (sp + word (dst + 8 * k)) 8 = readLE m (sp + word (src + 8 * k)) 8) :
    Copied sp src dst m0 heap (k + 1) := by
  refine ⟨fun i hi => ?_, fun i hi => (keep _ (by omega) (by omega)).trans (c.still i hi)⟩
  rcases (by omega : i < k ∨ i = k) with old | rfl
  · exact (keep _ (by omega) (by omega)).trans (c.done i old)
  exact new.trans (c.still i bound.1)

end BtcLean.Impl.ISA.Taproot
