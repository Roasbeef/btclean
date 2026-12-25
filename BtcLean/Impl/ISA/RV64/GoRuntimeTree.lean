import BtcLean.Impl.ISA.RV64.GoConcatFour
import BtcLean.Impl.ISA.RV64.GoRuntimeCalls
import BtcLean.Impl.ISA.RV64.TreeCalls

/-!
  # One library meets the contracts of the Taproot commitment check on RV64

  Checked claims:
  * The library serves TaggedHash for the three tags of the tree, the allocator
    of slices, the two comparisons and the key tweak.
  * It answers the request to join four strings.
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

private theorem tag_name (k : Taproot.TapTag) : tagName k.rv64.2.1 = k.name := by
  cases k <;> rfl

/-- The library serves the calls of the commitment check. -/
theorem commits (u : Usable p A) (small : most < 2 ^ 64) (digest : A.strict.charge 32 ≤ fee) :
    TreeCalls p (library A) A.strict depth most fee where
  tagged k I start input s e tag _ _ _ _ _ _ _ len _ _ actual _ room := by
    have hash : (Secp256k1.taggedHash k.name input).length = 32 := by
      rw [Secp256k1.taggedHash]
      exact Sha256.sha256_length _
    have eq : plan A s = (32, ret s (A.top s.mem) 0 0 (A.take s.mem 32 fun i =>
        (Secp256k1.taggedHash k.name input)[i]!.toBitVec)) := by
      unfold plan
      dsimp only
      rw [e.pc]
      iterate 23 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl, len, actual, tag, tag_name]
    obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 48)]) u (digest.trans room)
        fun i => (Secp256k1.taggedHash k.name input)[i]!.toBitVec
    refine answerTake eq (digest.trans room) ⟨⟨rfl, rfl, rfl⟩, read, write, fresh, live, ?_,
      effect.weaken digest⟩
    refine ShaReply.reads (by rw [hash]; rfl) (by rw [hash]; decide) fun j hj => ?_
    refine (bytes j (by rwa [hash] at hj)).trans ?_
    rw [getElem!_pos _ j hj]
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
      iterate 29 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl, left.bytes, right.bytes]
    change 0 < (bit _).toInt ↔ _
    cases Script.Taproot.bytesLe a b <;> decide
  tweak I start key hash s e slice actual _ _ _ := by
    have eq : plan A s = (0, Runtime.tweak s (tweaked key hash)) := by
      unfold plan
      dsimp only
      rw [e.pc]
      iterate 30 rw [ite_eq_right (by decide)]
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
  errors I start s e _ _ := by
    refine answer (n := 0) (t := ret s (bit (s.regs 11 = s.regs 12)) 0 0 s.mem) ?_ free
      kept_same ⟨⟨rfl, rfl, rfl⟩, ?_, .refl⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      iterate 31 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    change bit _ &&& 0xff = _
    by_cases same : s.regs 11 = s.regs 12 <;> simp [same, bit]

/-- The library answers the request to join four strings. The proofs use no
byte of the result. -/
theorem joinsFour : JoinsFour p (library A) A.strict := by
  have eq {s : State} (call : FourCall p s) : plan A s = (0, ret s 0 0 0 s.mem) := by
    unfold plan
    dsimp only
    rw [call.1]
    iterate 32 rw [ite_eq_right (by decide)]
  refine ⟨fun s call _ => ready (eq call) free kept_same,
    fun s call _ => ⟨_, rfl, ready (eq call) free kept_same⟩, fun s t call reply => ?_⟩
  obtain ⟨rfl, -⟩ := replied (eq call) reply
  exact ⟨rfl, rfl, rfl, ⟨fun _ h => h, Nat.le_add_right _ _⟩,
    fun _ _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.Runtime
