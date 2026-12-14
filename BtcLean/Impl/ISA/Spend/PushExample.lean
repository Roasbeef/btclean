import BtcLean.Impl.ISA.Spend.PositiveExample
import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Impl.ISA.RV64.EngineWitnessMemory

/-!
  # One input with two nonempty pushes for both btcd binaries

  Keep the transaction and flags of the OP_1 example. The selected
  coin now pays to a direct push of zero followed by PUSHDATA1 of
  one. MINIMALDATA is off. The first item is false and the
  second is true, so the final pop must select the second slot.

  Checked claims:
  * The selected coin's script parses as these two pushes and the
    independent script check accepts the selected input.
  * The common replay segments represent the same script bytes,
    input count and empty scriptSig on both architectures.
-/

namespace BtcLean.Impl.ISA.Spend.PushExample

open PositiveExample
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old separate)

/-- The locking script uses a direct push and a length-prefixed push. -/
def bytes : List UInt8 := [1, 0, 76, 1, 1]

/-- Each push supplies one byte of stack data. -/
def tokens : List Script.Token := [⟨1, [0]⟩, ⟨76, [1]⟩]

/-- The first spent output keeps its value and provenance. -/
def coin : Coin := ⟨⟨1000, ⟨⟨bytes, by decide⟩⟩⟩, ⟨1, false⟩⟩

/-- The other two spent outputs are unchanged. -/
def coins : List Coin := coin :: PositiveExample.coins.tail

/-- The list provides one spent output per input. -/
theorem ordered : coins.length = tx.body.inputs.val.length := rfl

/-- The first input has an empty scriptSig and spends the new coin. -/
theorem selected : tx.body.inputs.val[index]? = some input ∧ input.scriptSig.code.val = [] ∧
    coins[index]? = some coin := ⟨rfl, rfl, rfl⟩

/-- The selected locking script is the five-byte example. -/
theorem pk : coin.output.scriptPubKey.code.val = bytes := rfl

/-- The two reads consume the whole script and both payloads fit. -/
theorem seq : PushSequence bytes tokens :=
  .cons (rest := [76, 1, 1]) (by decide +kernel) (by decide) (by decide)
    (.cons (rest := []) (by decide +kernel) (by decide) (by decide) .nil)

/-- The independent script check accepts input zero. -/
theorem accepted : Script.scriptCheck flags coins index tx = true := by
  rw [scriptCheck_pushSequence flags ordered selected.1 selected.2.2 selected.2.1 pk seq
    (by decide) (by decide)]
  rfl

/-- Both targets use the same transaction fields, guard and caller
link. Only the script at 0x1000 differs from the OP_1 fixture. -/
def parts : List Segment :=
  .image 0x1000 (bytes.map UInt8.toBitVec).toArray ::
    (RV64.EngineWitness.parts.drop 1).take 17

variable {tail : List Segment}

/-- The installed script gives the byte at each represented offset. -/
theorem script (ok : Segment.ordered 0 (parts ++ tail) = true) :
    ∀ i (hi : i < bytes.length),
      Segment.load (parts ++ tail) (0x1000 + word i) = bytes[i].toBitVec := by
  intro i hi
  have mapped := Segment.mapped (base := 0x1000) (code := (bytes.map UInt8.toBitVec).toArray)
    (i := 0) ok rfl
  have seen := mapped i (by simpa using hi)
  simpa [word, getElem!_pos, hi] using seen

/-- The caller selects a nil scriptSig at index zero of three.
The architecture supplies access to the aligned input fields. -/
def entry {permit : Word → Nat → Prop} (ok : Segment.ordered 0 (parts ++ tail) = true)
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ old.toNat → permit a 8) :
    Entry permit (Segment.load (parts ++ tail)) old 0x2000 0 0 3 0 := by
  have field {i : Nat} {a v : Word} (idx : (parts ++ tail)[i]? = some (.field a v))
      (aligned : a.toNat % 8 = 0) (low : a.toNat + 8 ≤ old.toNat) :
      Field permit (Segment.load (parts ++ tail)) old a v :=
    ⟨access a aligned low, separate (by decide) (by omega) (.inr low), Segment.readField ok idx⟩
  exact ⟨0x3000, 0x4000, 0, 0, by decide, by decide, rfl,
    field (i := 2) rfl (by decide) (by decide), field (i := 1) rfl (by decide) (by decide),
    field (i := 4) rfl (by decide) (by decide), field (i := 7) rfl (by decide) (by decide),
    field (i := 8) rfl (by decide) (by decide), field (i := 9) rfl (by decide) (by decide)⟩

end BtcLean.Impl.ISA.Spend.PushExample
