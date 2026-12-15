import BtcLean.Impl.ISA.Spend.KeyHashDeletion
import BtcLean.Impl.ISA.Initial

/-!
  # Testing a legacy signature push in memory

  Both linked deletion loops compare the remaining script length
  against the push width before calling the byte comparison.

  Checked claims:
  * The length guard and byte comparisons together are equivalent to
    taking the candidate prefix from the independent Script bytes.
  * For P2PKH, the only possible hit is the hash push at offset two.
    The terminating cursor and all other opcode starts miss.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {m : Memory} {program pattern : Word} {i : Nat}
  {code data sig hash : List UInt8}

/-- The candidate fits in the remaining script and every byte at
the current address equals its counterpart in the pattern. -/
def PatternAt (m : Memory) (program pattern : Word) (off width size : Nat) : Prop :=
  off + width ≤ size ∧ ∀ j : Nat, j < width →
    m (program + word off + word j) = m (pattern + word j)

/-- At a cursor within the script, the length guard and pointwise
memory equality hold precisely for a full matching prefix. -/
theorem patternAt_take (cursor : i ≤ code.length)
    (script : ∀ j (hj : j < code.length), m (program + word j) = code[j].toBitVec)
    (push : ∀ j (hj : j < data.length), m (pattern + word j) = data[j].toBitVec) :
    PatternAt m program pattern i data.length code.length ↔
      (code.drop i).take data.length = data := by
  have addr (j : Nat) : program + word i + word j = program + word (i + j) := by
    rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
  constructor
  · rintro ⟨room, same⟩
    apply List.ext_getElem (by rw [List.length_take, List.length_drop]; omega)
    intro j hj hk
    have eq := same j hk
    rw [addr, script _ (by omega), push _ hk] at eq
    rw [List.getElem_take, List.getElem_drop]
    exact UInt8.toBitVec_inj.mp eq
  intro eq
  have room := congrArg List.length eq
  rw [List.length_take, List.length_drop] at room
  refine ⟨by omega, ?_⟩
  intro j hj
  have eq' := congrArg (fun xs => xs[j]?) eq
  rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega),
    List.getElem?_eq_getElem hj, Option.some.injEq, List.getElem_take, List.getElem_drop] at eq'
  rw [addr, script _ (by omega), push _ hj, eq']

/-- Among the five actual opcode starts and the end cursor,
only offset two can match, and it does so exactly when the complete
signature, including its final hash type, is the committed hash. -/
theorem keyHashPatternAt (size : hash.length = 20) (bound : sig.length ≤ 520)
    (cursor : i ∈ [0, 1, 2, 23, 24, 25])
    (script : ∀ j (hj : j < (payToPubKeyHashScript hash).length),
      m (program + word j) = (payToPubKeyHashScript hash)[j].toBitVec)
    (push : ∀ j (hj : j < (pushEncoding sig).length),
      m (pattern + word j) = (pushEncoding sig)[j].toBitVec) :
    PatternAt m program pattern i (pushEncoding sig).length 25 ↔ i = 2 ∧ sig = hash := by
  by_cases last : i = 25
  · subst i
    rw [PatternAt, signaturePush_length bound]
    split_ifs <;> simp
  have earlier : i ∈ [0, 1, 2, 23, 24] := by simpa [last] using cursor
  have inside : i ≤ (payToPubKeyHashScript hash).length := by
    rw [keyHashLength size]
    simp at earlier
    omega
  have relation := patternAt_take inside script push
  rw [keyHashLength size] at relation
  exact relation.trans (keyHashCursor_take size bound earlier)

end BtcLean.Impl.ISA.Spend
