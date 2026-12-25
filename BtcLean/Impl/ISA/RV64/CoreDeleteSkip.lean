import BtcLean.Impl.ISA.DeleteProgress
import BtcLean.Impl.ISA.RV64.CoreDeleteCompare

/-!
  # Skipping repeated patterns on RV64

  The scan drops every copy of the pattern that starts at the iterator.
  The next opcode is read behind the last copy.

  Checked claims:
  * The iterator moves exactly as far as the reference deletion does.
  * The match count rises by the number of copies.
  * Only the iterator changes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (dropRepeatedPrefix)
open StackBlock (spots)
open X86 (Counts.value Counts.add)

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script pattern pdata ptr z : Word} {pcap found q : Nat} {pat code : List UInt8}

/-- All copies at the iterator are skipped. -/
theorem deleteSkip (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (seek : DeleteSeek g r sp script pattern (ptr + word code.length) (ptr + word q) pdata z pcap
      pat.length (code.length - q) found)
    (within : q ≤ code.length) (small : code.length < 2 ^ 30) (some : 0 < pat.length)
    (short : pat.length < 2 ^ 30) (few : found ≤ q)
    (iter : readLE m (sp + 64#64) 8 = ptr + word q)
    (access : DataAccess p.readable pattern 8) (field : pcap ≠ 0 → readLE m pattern 8 = pdata)
    (readp : Span p.readable pdata pat.length) (readc : Span p.readable ptr code.length)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) 4320 pattern 32)
    (gapp : DisjointRead (sp - BitVec.ofNat 64 4096) 4320 pdata pat.length)
    (gapc : DisjointRead (sp - BitVec.ofNat 64 4096) 4320 ptr code.length)
    (pats : ShaReply.argument m pdata (word pat.length) = pat)
    (codes : ShaReply.argument m ptr (word code.length) = code) :
    CheckedArrives p ⟨seekHead pcap, r, m⟩ (fun t => ∃ j, t.pc = delete + 282 ∧
      Changes (spots sp [(64, 8)]) m t.mem ∧ q + j * pat.length ≤ code.length ∧
      DeleteSeek g t.regs sp script pattern (ptr + word code.length)
        (ptr + word (q + j * pat.length)) pdata z pcap pat.length
        (code.length - (q + j * pat.length)) (found + j) ∧
      readLE t.mem (sp + 64#64) 8 = ptr + word (q + j * pat.length) ∧
      dropRepeatedPrefix pat (code.drop q) = code.drop (q + j * pat.length)) := by
  have apart {a : Word} {n : Nat} (gap : DisjointRead (sp - BitVec.ofNat 64 4096) 4320 a n) :
      Clear (spots sp [(64, 8)]) a n := fun s mem i lt => by
    obtain rfl := List.mem_singleton.mp mem
    have := gap.storeField 4160 8 (by decide) i lt
    rwa [show sp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 4160 = sp + 64#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at this
  induction left : code.length - q using Nat.strongRecOn generalizing q r m found with
  | _ rem ih =>
  subst left
  obtain ⟨t1, path1, seek1, mem1, ⟨less, pc1⟩ | ⟨fit, pc1, a0, a1, a5, a4⟩⟩ :=
    seekFirst linked seek some (by omega) (by omega) access field
  · refine ⟨t1, path1, 0, pc1, mem1 ▸ .refl, by simpa using within, by simpa using seek1,
      by simpa [mem1] using iter, ?_⟩
    rw [dropRepeatedPrefix, dite_eq_right]
    · simp
    · rintro ⟨-, pre⟩
      have := (List.isPrefixOf_iff_prefix.mp pre).length_le
      rw [List.length_drop] at this
      omega
  obtain ⟨pc, r1, m1⟩ := t1
  dsimp only at *
  subst pc1 mem1
  have writes : ∀ s ∈ spots sp [(64, 8)], Span p.writable s.1 s.2 := room.spots (by decide)
  have valuec := Counts.value (n := code.length) (by omega)
  have valuep := Counts.value (n := pat.length) (by omega)
  have readq : Span p.readable (ptr + word q) pat.length := readc.field q _ (by omega)
  obtain ⟨t2, path2, mem2, kept2, ⟨all, pc2⟩ | ⟨bad, pc2⟩⟩ :=
    matchBytes linked some (by omega) a5 a1 a4 readp readq
  · have seek2 := seek1.same fun j mem => kept2 j (List.mem_cons_of_mem _ mem)
    have a0 := (kept2 10 (by simp)).trans a0
    obtain ⟨pc, r2, m2⟩ := t2
    dsimp only at *
    subst pc2 mem2
    have next : ptr + word q + word pat.length = ptr + word (q + pat.length) := by
      rw [BitVec.add_assoc, Counts.add]
    obtain ⟨t3, path3, pc3, seek3, mem3⟩ := seekAdvance (rest := code.length - (q + pat.length))
      linked room seek2 a0 (by omega)
      (by rw [BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' within]) (by omega) (by omega) short
    rw [next] at seek3 mem3
    have step2 : Changes (spots sp [(64, 8)]) m2 t3.mem := by
      rw [mem3]
      exact X86.StackReads.spot .refl _ (by decide)
    obtain ⟨pc, r3, m3⟩ := t3
    dsimp only at *
    subst pc3
    obtain ⟨t4, path4, j, pc4, keep4, fit4, seek4, iter4, drop4⟩ := ih _ (by omega)
      (q := q + pat.length) (linked.changes step2 writes) seek3 (by omega) (by omega)
      (by rw [mem3, X86.StackReads.eight])
      (fun some => (step2.read fun s mem i lt => apart gap s mem i (by omega)).trans (field some))
      ((step2.argument (valuep.symm ▸ apart gapp)).trans pats)
      ((step2.argument (valuec.symm ▸ apart gapc)).trans codes) rfl
    have count : q + pat.length + j * pat.length = q + (j + 1) * pat.length := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have total : found + 1 + j = found + (j + 1) := by omega
    rw [count] at fit4 seek4 iter4 drop4
    rw [total] at seek4
    refine ⟨t4, ((path1.trans path2).trans path3).trans path4, j + 1, pc4,
      step2.trans keep4, fit4, seek4, iter4, ?_⟩
    rw [dropRepeatedPrefix, dite_eq_left ⟨List.length_pos_iff.mp some,
      (prefix_test pats codes (by omega)).mpr all⟩, List.drop_drop]
    exact drop4
  · have seek2 := seek1.same fun j mem => kept2 j (List.mem_cons_of_mem _ mem)
    refine ⟨t2, path1.trans path2, 0, pc2, mem2 ▸ .refl, by simpa using within,
      by simpa using seek2, by simpa [mem2] using iter, ?_⟩
    rw [dropRepeatedPrefix, dite_eq_right]
    · simp
    · rintro ⟨-, pre⟩
      exact bad ((prefix_test pats codes (by omega)).mp pre)

end BtcLean.Impl.ISA.RV64.CoreSpend
