import BtcLean.Impl.ISA.X86.EvalStrictIntegers

/-!
  # The complete x86-64 DER body check

  Both length reads consume the original signature bytes. A missing
  or overflowing second field cannot reach the INTEGER checks.

  Checked claims:
  * A signature in the admitted size interval reaches the common DER result.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Strict

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data stop : Word} {sig : List UInt8} {a b n : Nat} {s t : State}

/-- The checked outer header and field lengths feed the two INTEGER
checks on the same bytes, deciding all tests after the size bound. -/
theorem checkContents (code : Mapped base coreAMD64IsValidSignatureEncoding s.mem)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p s.mem data sig) (pc : s.pc = base + 64)
    (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73)
    (src : s.regs 7 = data) (size : s.regs 6 = word sig.length) (zero : s.regs 2 = 0) :
    Decision p base s (contents sig) := by
  have start := header (f := s.flags) (fs := s.fsBase) code ex h lo hi src size zero
  rw [← pc] at start
  obtain ⟨_, t, run, dest, mem, tls, keep, z, ptr, n⟩ := start
  refine Decision.step run dest mem tls keep z ?_
  intro _ atCounts
  rw [← mem] at code h
  have read := counts (f := t.flags) (fs := t.fsBase) code ex h lo hi ptr n z
  dsimp only at read
  rw [← atCounts] at read
  obtain ⟨_, u, path, target, same, thread, kept, clear, dataAt, x, fit⟩ := read
  refine Decision.step path target same thread kept clear ?_
  intro lengths atTags
  rw [← same] at code h
  obtain ⟨y, index⟩ := fit lengths.1
  exact checkIntegers code ex h atTags lo lengths.2 dataAt clear x (small sig 3) index
    y (small sig _)

end BtcLean.Impl.ISA.X86.Eval.Strict
