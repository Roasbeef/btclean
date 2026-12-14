import BtcLean.Impl.ISA.RV64.ExecuteRecordReturn

/-!
  # Copying the RV64 verifier and its embedded record

  Checked claims:
  * The copy reads and writes a full word at a time.
  * With disjoint ranges it reproduces each word, including the low
    four bytes of the last slot without prescribing the padding.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {src dst : Word}

/-- The linked loops are unrolled copies. Each read sees the memory
left by the preceding write. -/
def copyVerifier (m : Memory) (src dst : Word) : Nat → Memory
  | 0 => m
  | n + 1 =>
    let next := copyVerifier m src dst n
    storeLE 8 next (dst + word (8 * n)) (readLE next (src + word (8 * n)) 8)

/-- A prefix of either the record or object copy preserves every outside read. -/
theorem copyVerifier_span (m : Memory) (src dst : Word) (n k : Nat)
    (le : n ≤ k) (fit : k ≤ 36) :
    Framed m (copyVerifier m src dst n) dst (8 * k) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [copyVerifier]
    apply Framed.write _ (ih (by omega))
    simp only [word, BitVec.toNat_ofNat]
    omega

/-- Any prefix of the copy leaves reads outside the result unchanged. -/
theorem copyVerifier_framed (m : Memory) (src dst : Word) (n : Nat) (le : n ≤ 14) :
    Framed m (copyVerifier m src dst n) dst 112 :=
  copyVerifier_span _ _ _ n 14 le (by decide)

/-- The whole object and the embedded record both reproduce each
source slot when the two ranges are disjoint. -/
theorem copyVerifier_slot (m : Memory) (k : Nat) (fit : k ≤ 36)
    (gap : DisjointRead dst (8 * k) src (8 * k))
    (i : Nat) (hi : i < k) :
    readLE (copyVerifier m src dst k) (dst + word (8 * i)) 8 =
      readLE m (src + word (8 * i)) 8 := by
  suffices ∀ n, i < n → n ≤ k → readLE (copyVerifier m src dst n) (dst + word (8 * i)) 8 =
      readLE m (src + word (8 * i)) 8 from this k hi le_rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro lower upper
    rw [copyVerifier]
    by_cases last : i = n
    · rw [last, Scan.read_eight]
      exact copyVerifier_span _ _ _ n k (by omega) fit _ _
        (gap.flip.storeField (8 * n) 8 (by omega)).flip
    have away : DisjointRead (dst + word (8 * n)) 8 (dst + word (8 * i)) 8 := by
      apply DisjointRead.atOffsets
      intro j
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [away.read_store, ih (by omega) (by omega)]

/-- Each copied slot contains the corresponding original source word. -/
theorem copyVerifier_word (m : Memory) (gap : DisjointRead dst 112 src 112)
    (i : Nat) (hi : i < 14) :
    readLE (copyVerifier m src dst 14) (dst + word (8 * i)) 8 =
      readLE m (src + word (8 * i)) 8 :=
  copyVerifier_slot m 14 (by decide) gap i hi

private theorem lowHalf (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- The first thirteen slots encode full words. The last holds a
four-byte method and padding which the client need not initialize. -/
def VerifierSlots (m : Memory) (base : Word) (r : Nat → Word) : Prop :=
  (∀ i, i < 13 → readLE m (base + word (8 * i)) 8 =
    r (if i < 8 then i + 10 else if i < 10 then i else i + 8)) ∧
  (readLE m (base + word 104) 4).truncate 32 = (r 21).truncate 32

/-- The copied record represents the very same register result,
including the hash type. -/
theorem VerifierSlots.copied (slots : VerifierSlots m src r)
    (gap : DisjointRead dst 112 src 112) :
    VerifierSlots (copyVerifier m src dst 14) dst r := by
  refine ⟨fun j hj => (copyVerifier_word m gap j (by omega)).trans (slots.1 _ hj), ?_⟩
  rw [lowHalf, show 104 = 8 * 13 by decide, copyVerifier_word m gap 13 (by decide),
    ← lowHalf]
  exact slots.2

end BtcLean.Impl.ISA.RV64.Execute
