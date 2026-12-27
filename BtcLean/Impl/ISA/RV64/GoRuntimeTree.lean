import BtcLean.Impl.ISA.RV64.GoRuntimeCalls
import BtcLean.Impl.ISA.RV64.TreeCalls

/-!
  # One library meets the contracts of the Taproot commitment check on RV64

  Checked claims:
  * The library serves the allocator of slices, the comparison of two hashes and
    the key tweak.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (tweaked tweaked_length)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {m : Memory} {s : State}
  {depth fee most : Nat} {a : Word} {bytes : List UInt8}

private theorem kept_same : Kept A m m := .inl fun _ _ => rfl

private theorem put_byte {i : Nat} (hi : i < bytes.length) (small : bytes.length < 2 ^ 64) :
    put m a bytes (a + word i) = bytes[i].toBitVec := by
  have off : (a + word i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  rw [put, off, ite_eq_left hi, List.getD_eq_getElem _ _ hi]

private theorem put_changes : Changes [(a, bytes.length)] m (put m a bytes) := fun x out => by
  have := out _ (.head _)
  dsimp only at this
  rw [put, ite_eq_right (by omega)]

/-- The library serves the calls of the commitment check. -/
theorem commits (u : Usable p A) (small : most < 2 ^ 64) :
    TreeCalls p (library A) A.strict depth most fee where
  make I start n s e type _ _ cap fits room := by
    obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 24)]) u room fun _ => 0
    refine answerTake (plan_slice e.pc ?_) room ⟨⟨rfl, rfl, rfl⟩, read, write, fresh, live, effect⟩
    rw [type, cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.one_mul _
  compare I start a b s e left right _ _ := by
    refine answer (n := 0) (t := ret s (bit (!Script.Taproot.bytesLe a b)) 0 0 s.mem) ?_ free
      kept_same ⟨⟨rfl, rfl, rfl⟩, ?_, .refl⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      iterate 24 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl, left.bytes, right.bytes]
    change 0 < (bit _).toInt ↔ _
    cases Script.Taproot.bytesLe a b <;> decide
  tweak I start key hash s e slice actual _ _ _ := by
    have eq : plan A s = (0, Runtime.tweak s (tweaked key hash)) := by
      unfold plan
      dsimp only
      rw [e.pc]
      iterate 25 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl, slice.bytes, actual]
    generalize found : tweaked key hash = r at eq
    rcases r with _ | ⟨odd, out⟩
    · exact answer eq free kept_same ⟨⟨rfl, rfl, rfl⟩,
        ⟨fun _ => by change (1 : Word) ≠ 0; decide, fun _ _ no => by cases no⟩,
        GoEffect.refl.weaken (Nat.zero_le _)⟩
    have size : out.length = 32 := tweaked_length found
    have writes : Changes [(s.regs 2 + word 40, 32)] s.mem (put s.mem (s.regs 2 + word 40) out) :=
      size ▸ put_changes
    refine answer eq free (kept_changes writes fun _ => slots (off := 40) (k := 32) e (by decide))
      ⟨⟨rfl, rfl, rfl⟩, ⟨fun no => (by cases no), fun _ _ same => ?_⟩, ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
      refine ⟨rfl, ?_, ShaReply.reads (by rw [size]; rfl) (by rw [size]; decide)
        fun j hj => put_byte hj (by rw [size]; decide)⟩
      change bit odd &&& 0xff = _
      cases odd <;> rfl
    refine ((stacked (off := 40) (k := 32) e (by decide) writes).mono fun r one => ?_).weaken
      (Nat.zero_le _)
    obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 32, by rw [BitVec.add_assoc]; rfl, show 32 + 32 ≤ 88 by decide⟩

end BtcLean.Impl.ISA.RV64.Runtime
