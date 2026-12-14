import BtcLean.Impl.ISA.RV64.BuildWitnessBox
import BtcLean.Impl.ISA.RV64.EngineParseInput
import BtcLean.Impl.ISA.RV64.ExecuteFrame

/-!
  # The RV64 Go witness helper in the constructor's stack space

  The witness helper fits in the storage already available for
  parsing. Across the external conversion the runtime must protect
  the helper's link as well as the constructor's live words.

  Checked claims:
  * The loaded symbols survive the constructor's earlier calls.
  * The existing constructor and parser resources suffice for
    all stack accesses by the helper and witness recognizer.
  * The converted error is disjoint from the constructor's frame.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old g cap : Word} {respond : State → Option State}
  {s t : State}

/-- The witness helper, recognizer, conversion trampoline, runtime
entry and error interface table live outside the constructor frame. -/
structure Image (p : Permissions) (live : Word → Prop) (m : Memory) (old : Word) : Prop where
  /-- The witness builder is loaded and executable. -/
  build : Loaded live old m btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram
    (TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
  /-- The witness recognizer is loaded and executable. -/
  test : Loaded live old m btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram
    (TextAccess p btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)
  /-- The conversion trampoline is loaded and executable. -/
  jump : Loaded live old m btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
    (TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
  /-- The runtime conversion entry is loaded and executable. -/
  box : Loaded live old m btcdRV64ConvTBase btcdRV64ConvT
    (TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size)
  /-- The Go error interface table is loaded and readable. -/
  table : Loaded live old m btcdRV64ErrorITabBase btcdRV64ErrorITab
    (Span p.readable btcdRV64ErrorITabBase btcdRV64ErrorITab.size)

/-- Preserving the caller's live memory outside the constructor
frame preserves all five witness helper symbols. -/
theorem Image.after (image : Image p live m old) (kept : Preserved live old 296 m heap) :
    Image p live heap old :=
  ⟨image.build.after kept, image.test.after kept, image.jump.after kept, image.box.after kept,
    image.table.after kept⟩

/-- The witness helper's frame starts 88 bytes below the constructor. -/
def frame (old : Word) : Word := Execute.base old + 8

/-- The helper's top is the constructor's stack pointer. -/
theorem caller (old : Word) : frame old + 88 = old := by
  simp only [frame, Execute.base, BitVec.add_assoc]
  exact child_top old

/-- The helper can use the part of the parser frame below the caller
and the outgoing slots covered by the constructor permissions. -/
theorem region {allow : Word → Prop} (low : Span allow (child old) 248)
    (high : Span allow old 296) : Span allow (frame old) 153 :=
  (Execute.region low high).field 8 153 (by decide)

/-- Reads outside the original stack regions miss every helper store. -/
theorem separate {a : Word} {n : Nat} (away : Clear old a n) :
    DisjointRead (frame old) 153 a n :=
  (Execute.separate away).1.storeField 8 153 (by decide)

/-- The runtime must preserve the helper's link at its own stack
pointer along with the live bytes inherited from the constructor. -/
def protect (live : Word → Prop) (old : Word) : Word → Prop :=
  withObject live (frame old) 8

/-- The copy at the helper's stack depth is outside the constructor.
The conversion contract excludes the low part, and the caller protects
the remainder as live argument slots. -/
theorem boxOutside {src dst : Word} (slots : LiveFrame live old)
    (copy : Spend.Copies (protect live old) p.readable m heap (frame old) src dst) :
    DisjointRead old 296 dst 24 := by
  have low := copy.2.2.1.storeField 88 72 (by decide)
  change DisjointRead (frame old + 88) 72 dst 24 at low
  rw [caller] at low
  have high := copy.1.apart (slots.2.mono (fun _ h => Or.inl h))
  apply DisjointRead.flip
  intro i hi
  by_cases ge : 72 ≤ i
  · have addr : old + BitVec.ofNat 64 i = old + 72 + BitVec.ofNat 64 (i - 72) := by
      rw [BitVec.add_assoc]
      apply congrArg (old + ·)
      change BitVec.ofNat 64 i = BitVec.ofNat 64 72 + _
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le ge]
    rw [addr]
    exact high.flip _ (by omega)
  exact low.flip i (by omega)

end BtcLean.Impl.ISA.RV64.BuildWitness
