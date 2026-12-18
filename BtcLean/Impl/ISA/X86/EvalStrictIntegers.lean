import BtcLean.Impl.ISA.X86.EvalStrictDecision

/-!
  # Checking the two x86-64 INTEGERs

  Both signs and padding checks use the same reached signature
  bytes and the sizes computed from the original header.

  Checked claims:
  * The tag, sign and padding checks return precisely the two INTEGER conditions.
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

/-- Starting with the measured lengths and pointer, the four checked
branches decide the INTEGER conditions at the common epilogue. -/
theorem checkIntegers (code : Mapped base coreAMD64IsValidSignatureEncoding s.mem)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p s.mem data sig) (pc : s.pc = base + 115) (lo : 9 ≤ sig.length)
    (room : a + b + 7 = sig.length) (src : s.regs 0 = data) (zero : s.regs 2 = 0)
    (left : s.regs 7 = word a) (fit : a < 256) (next : s.regs 9 = word (a + 7))
    (right : s.regs 8 = word b) (fits : b < 256) :
    Decision p base s (integers sig a b) := by
  have call := firstTag (f := s.flags) (fs := s.fsBase) code ex h lo src zero left fit
  rw [← pc] at call
  obtain ⟨_, t, run, dest, mem, thread, keep, z, loc, count, y, after⟩ := call
  refine Decision.step run dest mem thread keep z ?_
  intro good atLeft
  rw [← mem] at code h
  have first := firstSign (f := t.flags) (fs := t.fsBase) code ex h lo loc z count fit good.2
  rw [← atLeft] at first
  obtain ⟨_, u, path, addr, stored, tls, kept, clear, ptr, len, size, endAt⟩ := first
  refine Decision.step path addr stored tls kept clear ?_
  intro _ atTag
  rw [← stored] at code h
  have tag := secondTag (f := u.flags) (fs := u.fsBase) code ex h (by omega) ptr clear
    len fit (size.trans (y.trans right)) fits
  rw [← atTag] at tag
  obtain ⟨_, v, trace, target, same, fs, save, _, dataAt, x, second, tail⟩ := tag
  refine Decision.step trace target same fs save ‹v.regs 2 = 0› ?_
  intro valid atRight
  rw [← same] at code h
  have last := lastSign (f := v.flags) (fs := v.fsBase) code ex h room dataAt x fit
    (tail.trans (endAt.trans (after.trans next))) second fits valid.2
  rw [← atRight] at last
  obtain ⟨_, w, done, addr, same, fs, kept, value⟩ := last
  exact ⟨w, done, addr, same, fs, kept, by simpa only [decide_eq_true_eq] using value⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
