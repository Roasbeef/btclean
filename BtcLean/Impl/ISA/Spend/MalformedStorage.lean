import BtcLean.Impl.ISA.RV64.EngineResponderBox
import BtcLean.Impl.ISA.VerifyMessage

/-!
  # Storage for a malformed push in both Go callers

  The runtime first concatenates the four strings from the failed
  read. The conversion then copies the three words supplied by the
  caller. A protected byte separates the two free regions so a single
  contiguous allocation cannot occupy both.

  Checked claims:
  * The first region holds every permitted concatenation.
  * For any input string in free storage there is a disjoint region
    for the error. The copy preserves both the string and live bytes.
-/

namespace BtcLean.Impl.ISA.Spend.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open RV64 (Span)
open RV64.EngineWitness (window interval separate copyError copyRead)
open Tokenizer

/-- The first two object allocations and all caller memory below the
two free regions, together with a byte separating them, are live. -/
def protect (x : Word) : Prop :=
  x.toNat < 0x4050000 ∨ x.toNat = 0x405ffff

/-- A range below both free regions is preserved by both helpers. -/
theorem below {a : Word} {n : Nat} (bound : a.toNat + n ≤ 0x4050000) :
    Span protect a n :=
  interval (by omega) fun _ _ hi => Or.inl (by omega)

/-- Choose a free object disjoint from the incoming string. -/
def target (ptr : Word) : Word :=
  if ptr.toNat < 0x4060000 then window 6 else window 5

variable {readable : Word → Prop} {parts : List (Word × Word)} {ptr len src : Word}
  {m : Memory}
  (access : ∀ {a : Word} {n : Nat}, a.toNat + n ≤ 0x4070000 → Span readable a n)

include access

/-- Writing the four strings in argument order meets the Go string
contract and preserves all protected memory. -/
theorem concatenate (m : Memory) (args : ConcatInput readable parts) :
    let out := VerifyMessage.write m (window 5) parts
    Keeps protect m out ∧ MadeString protect readable m out parts (window 5)
      (word (messageSize parts)) := by
  have size := args.2.2
  have width : (word (messageSize parts)).toNat = messageSize parts := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have storage : Storage protect readable (window 5) (messageSize parts) := by
    have start : (window 5).toNat = 0x4050000 := rfl
    refine ⟨by decide, access (by omega), interval (by omega) ?_⟩
    intro x lo hi
    unfold protect
    omega
  refine ⟨?_, VerifyMessage.made (by rwa [width]) width⟩
  intro x hx
  apply dite_eq_right
  intro hit
  have outside := storage.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
  exact outside hx

private theorem region (storage : Storage protect readable ptr len.toNat) :
    Storage protect readable (target ptr) 24 ∧ (target ptr).toNat % 8 = 0 ∧
    DisjointRead (target ptr) 24 ptr len.toNat := by
  have fit := storage.2.2.1
  unfold target
  split
  · rename_i low
    have top : ptr.toNat + len.toNat ≤ 0x4060000 := by
      by_contra! overlap
      have hit := storage.2.2.2 (0x405ffff - ptr.toNat) (by omega)
      apply hit
      right
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨⟨by decide, access (by decide), interval (by decide) ?_⟩, by decide,
      separate (by decide) fit (.inr top)⟩
    intro x lo hi
    change 0x4060000 ≤ x.toNat at lo
    unfold protect
    omega
  · rename_i high
    refine ⟨⟨by decide, access (by decide), interval (by decide) ?_⟩, by decide,
      separate (by decide) fit (.inl ?_)⟩
    · intro x lo hi
      change 0x4050000 ≤ x.toNat at lo
      change x.toNat < 0x4050000 + 24 at hi
      unfold protect
      omega
    · change 0x4050000 + 24 ≤ ptr.toNat
      omega

/-- The conversion copies the actual error value from the supplied
address and leaves the entire description intact. -/
theorem convert (storage : Storage protect readable ptr len.toNat)
    (value : ErrorValueAt m src ptr len) :
    let out := copyError m src (target ptr)
    Keeps protect m out ∧ Boxed protect readable m out (target ptr) ptr len := by
  obtain ⟨room, align, apart⟩ := region access storage
  refine ⟨?_, room, align, apart, ?_, ?_⟩
  · intro x hx
    apply ite_eq_right
    intro hit
    have outside := room.2.2.2 _ hit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
    exact outside hx
  · have first := copyRead m src (target ptr) 0 8 (by decide)
    rw [add_zero, add_zero] at first
    exact ⟨first.trans value.1, (copyRead _ _ _ 8 8 (by decide)).trans value.2.1,
      (copyRead _ _ _ 16 8 (by decide)).trans value.2.2⟩
  · apply List.ext_getElem
    · simp only [stringBytes, List.length_ofFn]
    intro i hi hj
    simp only [stringBytes, List.getElem_ofFn, copyError]
    simp only [stringBytes, List.length_ofFn] at hj
    exact ite_eq_right (Nat.not_lt.mpr (apart i hj))

end BtcLean.Impl.ISA.Spend.Malformed
