import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # Answers that meet more than one contract

  Several contracts have `memcpy`, `memset`, `memmove` or `memcmp`. Each states the effect
  in its own words. One answer must meet all of them.

  Checked claims:
  * `exists_copied`, `exists_filled`, `exists_compared`: there is an answer.
  * `Copied.sha`, `Filled.sha`: the answers in the words of the hash contract.
  * `order_of_response`: the sign of a comparison in the words of `moveLibrary`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Copied heapScratch)
open CoreSha (Back)

variable {s t : State} {m : Memory} {a b v : Word} {n : Nat}

private theorem word_index {i : Nat} (n : Word) (lt : i < n.toNat) (a : Word) :
    (a + word i - a).toNat = i := by
  have := n.isLt
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  omega

private theorem respond (s : State) (f : Nat → BitVec 8) : ∃ t, Back s t ∧
    Changes ((s.regs 10, (s.regs 12).toNat) :: heapScratch s) s.mem t.mem ∧
    (∀ i < (s.regs 12).toNat, t.mem (s.regs 10 + word i) = f i) ∧ t.regs 10 = s.regs 10 := by
  refine ⟨⟨s.regs 1, s.regs, fun x => if (x - s.regs 10).toNat < (s.regs 12).toNat then
    f (x - s.regs 10).toNat else s.mem x⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun x gap => ?_,
    fun i lt => ?_, rfl⟩
  · exact ite_eq_right (not_lt.mpr (gap _ List.mem_cons_self))
  · dsimp only
    rw [word_index _ lt, ite_eq_left lt]

/-- An answer of `memcpy` and `memmove`. -/
theorem exists_copied (s : State) : ∃ t, Back s t ∧ Copied s t :=
  respond s fun i => s.mem (s.regs 11 + word i)

/-- An answer of `memset`. -/
theorem exists_filled (s : State) : ∃ t, Back s t ∧ Filled s t :=
  respond s fun _ => (s.regs 11).setWidth 8

private theorem argument_eq {m : Memory} {l : List UInt8} (len : l.length = n)
    (same : ∀ i (lt : i < l.length), UInt8.ofBitVec (m (a + word i)) = l[i]) (size : v.toNat = n) :
    ShaReply.argument m a v = l := by
  subst size
  refine List.ext_getElem (by simp [ShaReply.argument, len]) fun i _ lt => ?_
  rw [← same i lt]
  simp [ShaReply.argument]

/-- `memcpy` in the words of the hash contract. -/
theorem Copied.sha (h : Copied s t) :
    Changes (CoreSha.Service.writes s .copy) s.mem t.mem ∧ CoreSha.Service.effect s t .copy := by
  refine ⟨h.1.mono (by simp [heapScratch, CoreSha.Service.writes]), ?_, h.2.2⟩
  refine argument_eq (n := (s.regs 12).toNat) (by simp [ShaReply.argument]) (fun i lt => ?_) rfl
  have lt : i < (s.regs 12).toNat := by simpa [ShaReply.argument] using lt
  rw [h.2.1 i lt]
  simp [ShaReply.argument]

/-- `memset` in the words of the hash contract. -/
theorem Filled.sha (h : Filled s t) :
    Changes (CoreSha.Service.writes s .fill) s.mem t.mem ∧ CoreSha.Service.effect s t .fill := by
  refine ⟨h.1.mono (by simp [heapScratch, CoreSha.Service.writes]), ?_, h.2.2⟩
  refine argument_eq (n := (s.regs 12).toNat) (by simp) (fun i lt => ?_) rfl
  have lt : i < (s.regs 12).toNat := by simpa using lt
  rw [h.2.1 i lt]
  simp

private theorem bytes_split (m : Memory) (a : Word) {i : Nat} (lt : i < n) :
    Core.Memcmp.bytes m a n = (Core.Memcmp.bytes m a n).take i ++
      UInt8.ofBitVec (m (a + word i)) :: (Core.Memcmp.bytes m a n).drop (i + 1) := by
  have at_ : (Core.Memcmp.bytes m a n)[i]'(by simpa [Core.Memcmp.bytes]) =
      UInt8.ofBitVec (m (a + word i)) := by simp [Core.Memcmp.bytes]
  rw [← at_, ← List.drop_eq_getElem_cons, List.take_append_drop]

/-- The two contracts for `memcmp` agree on the sign. -/
theorem order_of_response (h : Core.Memcmp.Response m a b n v)
    (wide : (v.truncate 32).signExtend 64 = v) : Order m a b n v := by
  refine ⟨v.truncate 32, wide.symm, fun all => ?_, fun i lt before ne => ?_⟩
  · refine (Core.Memcmp.Result.zero h).mpr
      (List.ext_getElem (by simp [Core.Memcmp.bytes]) fun i lt _ => ?_)
    have lt : i < n := by simpa [Core.Memcmp.bytes] using lt
    simp [Core.Memcmp.bytes, all i lt]
  · have same : (Core.Memcmp.bytes m a n).take i = (Core.Memcmp.bytes m b n).take i := by
      refine List.ext_getElem (by simp [Core.Memcmp.bytes]) fun j lt' _ => ?_
      have less : j < i := by simp [Core.Memcmp.bytes] at lt'; omega
      simp [Core.Memcmp.bytes, before j less]
    rw [Core.Memcmp.Response, bytes_split m a lt, bytes_split m b lt, same,
      Core.Memcmp.Result.prefix, Core.Memcmp.Result.first
        (fun eq => ne (congrArg UInt8.toBitVec eq))] at h
    have differ : (m (a + word i)).toNat ≠ (m (b + word i)).toNat := fun eq =>
      ne (BitVec.eq_of_toNat_eq eq)
    change compare (v.truncate 32).toInt 0 =
      compare (m (a + word i)).toNat (m (b + word i)).toNat at h
    have zero : v.truncate 32 = 0#32 ↔ (v.truncate 32).toInt = 0 :=
      (BitVec.toInt_inj (x := v.truncate 32) (y := 0#32)).symm
    rcases Nat.lt_trichotomy (m (a + word i)).toNat (m (b + word i)).toNat with less | eq | more
    · rw [Nat.compare_eq_lt.mpr less, Int.compare_eq_lt] at h
      exact ⟨fun eq => by rw [zero] at eq; omega, iff_of_true h less⟩
    · exact absurd eq differ
    · rw [Nat.compare_eq_gt.mpr more, Int.compare_eq_gt] at h
      exact ⟨fun eq => by rw [zero] at eq; omega, iff_of_false (by omega) (by omega)⟩

/-- An answer of `memcmp`. -/
theorem exists_compared (s : State) : ∃ t, Back s t ∧ t.mem = s.mem ∧
    Core.Memcmp.Response s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat (t.regs 10) ∧
    ((t.regs 10).truncate 32).signExtend 64 = t.regs 10 := by
  obtain ⟨v, answer, wide⟩ :=
    Core.Memcmp.Response.canonical s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat
  refine ⟨⟨s.regs 1, fun j => if j = 10 then v else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ite_eq_right ?_⟩, rfl, answer, wide⟩
  rintro rfl
  exact absurd mem (by decide)

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
