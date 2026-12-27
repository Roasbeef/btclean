import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # Hashes that the code moves on x86-64

  The compiler moves a hash with two moves of sixteen bytes. The symbolic run
  knows the four words. The tactic `xgo_hash` goes from the words to the bytes.

  Checked claims:
  * `Bytes.words`: four equal words are the same hash.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (copy_words)
open BtcLean.Impl.ISA.Symbolic

/-- A hash has the same bytes where its four words are the same. -/
theorem Bytes.words {m heap : Memory} {a b : Word} {xs : List UInt8}
    (h : Symbolic.Bytes m a xs) (size : xs.length = 32)
    (one : readLE heap b 8 = readLE m a 8)
    (two : readLE heap (b + 8#64) 8 = readLE m (a + 8#64) 8)
    (three : readLE heap (b + 16#64) 8 = readLE m (a + 16#64) 8)
    (four : readLE heap (b + 24#64) 8 = readLE m (a + 24#64) 8) : Symbolic.Bytes heap b xs := by
  refine fun i lt => (copy_words (n := 4) (fun k less => ?_) i (by omega)).trans (h i lt)
  interval_cases k
  · simpa using one
  · exact two
  · exact three
  · exact four

/-- Prove that a hash has arrived. The argument says where it was. -/
macro (name := xgoHashTactic) "xgo_hash " h:term " with " size:term : tactic => `(tactic|
  (refine Bytes.words $h $size ?_ ?_ ?_ ?_ <;>
    simp only [readMemory, BitVec.add_assoc, addLiterals]))

end BtcLean.Impl.ISA.X86.Go
