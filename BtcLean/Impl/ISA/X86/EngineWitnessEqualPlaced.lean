import BtcLean.Impl.ISA.X86.EngineWitnessEqualLinks

/-!
  # Returning a Boolean to x86-64 opcodeEqualVerify

  Checked claims:
  * The client returns the digest comparison as the top stack
    item and preserves the first two unlocking slices.
  * A match allocates and fills a single byte while a mismatch
    uses the nil slice.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {s t : State}

/-- The comparison and the optional allocation run on this
caller with a fresh result at the top of the stack. -/
def EqualityResult (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (s t out : State) : Prop :=
  let bit := decide (Hash160.hash160 key.data = h)
  ComparisonAt sig h signature key s t ∧
  (∃ enc post, Encoded bit t enc ∧ PlacedEqual bit enc post ∧ EqualBack post out) ∧
  EqualStack m out.mem sig signature key bit ∧ VerifyLinks out.mem

/-- The same commitment and digest that enter the comparator
determine the Boolean seen by the caller. -/
theorem ComparisonAt.placeIn
    (test : ComparisonAt sig h signature key s t)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (call : EqualCall m
      sig h signature key v s)
    (src : ParseInput permissions live
      m
      old 0x6000 0xc000 (word sig.length) sig) :
    ∃ out, EqualityResult m
      sig h signature key s t out := by
  obtain ⟨⟨_, _, _, _, _, _, c⟩, _, _, _, _, _, _, code, _⟩ := id call
  obtain ⟨enc, x⟩ := test.encodeIn ok c.kept code
  obtain ⟨seen, head, items, _⟩ := id test
  have prior := seen.kept c.kept
  have hold : Core.Heap.Preserved live old 296
      m enc.mem := by
    rw [x.mem]
    exact boolHeap_kept _ prior
  obtain ⟨post, run⟩ := x.place seen head ((DigestLayout.setupIn ok).after hold)
    ((equalCodeIn ok).after hold)
  obtain ⟨out, back⟩ := run.leave x seen ((equalCodeIn ok).after (run.kept x prior))
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := id back
  refine ⟨out, test, ⟨enc, post, x, run, back⟩, ?_⟩
  rw [mem]
  exact ⟨run.stack x head items.1 src prior, run.links x seen call⟩

/-- The original loader supplies the same reads on zero-filled memory. -/
theorem ComparisonAt.place
    (test : ComparisonAt sig h signature key s t)
    (ok : Segment.ordered 0
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true)
    (call : EqualCall (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      sig h signature key v s)
    (src : ParseInput permissions live
      (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      old 0x6000 0xc000 (word sig.length) sig) :
    ∃ out, EqualityResult (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      sig h signature key s t out :=
  ComparisonAt.placeIn test (.stock ok) call src

/-- The two-script caller reaches the outer equality check
with the bit returned by the linked inner handler. -/
def EqualPlaced (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualReady i count sig h signature key fun _ z =>
    ∃ s t out, EqualCall m sig h signature key z s ∧ EqualityResult m sig h signature key s t out

/-- The x86-64 caller returns from opcodeEqual at the actual
wrapper link with the committed hash match encoded on the stack. -/
theorem equalPlaced (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualPlaced i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  apply HashThrough.continueWith (equalCompared valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, path, ready, items,
    pushed, trace, again, operands, code, s, result, call, test⟩
  obtain ⟨last, placed⟩ := test.place ok call src
  exact ⟨origin, t, v, out, z, back, kept, path, ready, items, pushed, trace, again,
    operands, code, s, result, last, call, placed⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
