import BtcLean.Impl.ISA.RV64.CoreLaxDer

/-!
  # The final conversion in the lax DER parser on RV64

  Checked claims:
  * Two integers of at most 32 significant bytes give the reference
    signature.
  * The second integer is copied behind the first one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open X86.Eval.PubKey (FieldAt)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {mine : List (Word × Nat)} {k : Nat}
  {cell sp obj back data : Word} {g : Nat → Word} {u : State} {post : State → Prop}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {body a b l r : List UInt8} {i n : Nat}

/-- The path with both integers in the pair. -/
theorem LaxJob.measured (job : LaxJob p H lib S base cell sp obj back encode sig)
    (h : LaxMemory H S base mine k start sp obj (readLE base cell 8) back g u.mem)
    (hold : LaxHold g sp obj cell u.regs)
    (path : (u.pc = laxRule + 550 ∧ u.regs 8 = 0) ∨ (u.pc = laxRule + 316 ∧ u.regs 23 = 0))
    (left : a.length ≤ 32) (right : b.length ≤ 32)
    (pair : FieldAt u.mem (sp + 8#64) (compactField a ++ compactField b))
    (parsed : Der.parseLax body = some (if (a.length ≤ 32 ∧ natOfBytes a < groupOrder) ∧
      (b.length ≤ 32 ∧ natOfBytes b < groupOrder) then (natOfBytes a, natOfBytes b) else (0, 0)))
    (next : LaxNext p lib sp obj back g sig body start post) : Served p lib post u := by
  have input : ShaReply.argument u.mem (sp + 8#64) 64 = compactField a ++ compactField b := by
    refine ShaReply.reads ?_ ?_ pair <;>
      rw [List.length_append, compactField_length left, compactField_length right] <;> decide
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  have ks := job.held.session job.ses h.work
  obtain ⟨u1, path1, call1, a0, a1, a2⟩ := laxMeasured ks.linked (hold 21 (by simp))
    (hold 18 (by simp)) (hold 2 (by simp)) (hold 20 (by simp)) ks.secp path
  refine .code path1 (job.compact h call1 (by decide) a0 a1 a2 fun u2 code site2 h2 _ status
    reply => ?_)
  rw [input] at reply
  obtain ⟨-, rfl, object⟩ := reply
  obtain ⟨pc2, r2, m2⟩ := u2
  obtain ⟨pc3, top3, kept3⟩ := site2
  dsimp only at *
  have hold3 : LaxHold g sp obj cell r2 := fun j mem => by
    refine Eq.trans ?_ (hold j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | mem
    · exact top3.trans (hold 2 (by simp)).symm
    · have own : j ∈ CoreSha.saved := by
        simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false]
        omega
      exact (kept3 j own).trans (ite_eq_right (by omega))
  have first : (compactField a ++ compactField b).take 32 = compactField a := by
    rw [List.take_append_of_le_length (compactField_length left).ge,
      List.take_of_length_le (compactField_length left).le]
  have second : (compactField a ++ compactField b).drop 32 = compactField b := by
    rw [List.drop_append_of_le_length (compactField_length left).ge,
      List.drop_of_length_le (compactField_length left).le, List.nil_append]
  unfold compactOutput compactCode at object
  unfold compactCode at status
  rw [first, second, compactField_value, compactField_value] at object status
  by_cases small : natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder
  · rw [ite_eq_left small] at object status
    rw [ite_eq_left ⟨⟨left, small.1⟩, right, small.2⟩] at parsed
    obtain ⟨u3, path3, pc4, mem4, kept4, one⟩ :=
      laxFinish (r := r2) (job.ses.code h2.work) (.inr ⟨pc3, status⟩)
    refine .code path3 (job.done (mem4 ▸ h2) pc4 (fun j mem => ?_) ?_ next)
    · refine (kept4 j ?_).trans (hold3 j mem)
      simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
    · unfold LaxAnswer
      rw [parsed]
      exact ⟨one, by rw [mem4]; exact object⟩
  · rw [ite_eq_right small] at status
    rw [ite_eq_right fun both => small ⟨both.1.2, both.2.2⟩] at parsed
    exact job.zero (u := ⟨pc2, r2, m2⟩) h2 hold3 (.inr (.inr ⟨pc3, status⟩)) parsed next

/-- The significant bytes at a position. -/
theorem digits_length {z : Nat} (fit : i + n ≤ body.length) (le : z ≤ n)
    (eq : digitsAt body i n = (body.drop (i + z)).take (n - z)) :
    (digitsAt body i n).length = n - z := by
  rw [eq, List.length_take, List.length_drop]
  omega

/-- The path from the second integer on. -/
theorem LaxJob.right (job : LaxJob p H lib S base cell sp obj back encode sig)
    (h : LaxMemory H S base mine k start sp obj (readLE base cell 8) back g u.mem)
    (hold : LaxHold g sp obj cell u.regs) (pc : u.pc = laxRule + 332)
    (bytes : SigBytes p u.mem data body) (read : Span p.readable data body.length)
    (away : Apart S (data, body.length)) (bound : body.length < 2 ^ 31) (src : u.regs 9 = data)
    (pos : u.regs 22 = word i) (count : u.regs 23 = word n) (fit : i + n ≤ body.length)
    (more : 0 < n)
    (path : (u.regs 8 = 0 ∧ a.length ≤ 32 ∧
      FieldAt u.mem (sp + 8#64) (compactField a ++ List.replicate 32 0)) ∨
      (u.regs 8 = 1 ∧ ¬a.length ≤ 32))
    (parsed : Der.parseLax body = some (if (a.length ≤ 32 ∧ natOfBytes a < groupOrder) ∧
      ((digitsAt body i n).length ≤ 32 ∧ natOfBytes (digitsAt body i n) < groupOrder) then
        (natOfBytes a, natOfBytes (digitsAt body i n)) else (0, 0)))
    (next : LaxNext p lib sp obj back g sig body start post) : Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨⟨pc1, r1, m1⟩, path1, z, le, eq, mem, keep, rest⟩ :=
    laxRight (job.ses.code h.work) bytes bound src pos count fit more
  dsimp only at *
  subst mem
  have hold1 : LaxHold g sp obj cell r1 := fun j mem => (keep j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega)).trans (hold j mem)
  have size := digits_length fit le eq
  refine .code path1 ?_
  by_cases few : n - z ≤ 32
  · rw [ite_eq_left few] at rest
    obtain ⟨pc2, link, dst, src2, count2⟩ := rest
    rw [show r0 21 = sp + 8#64 from hold 21 (by simp), BitVec.add_assoc] at dst
    have low : Part (sp + (8#64 + word (64 - (n - z))), n - z) (laxLow sp) := by
      refine laxLow_slot _ _ ?_
      have : (word (64 - (n - z))).toNat = 64 - (n - z) := X86.Counts.value (by omega)
      rw [BitVec.toNat_add, BitVec.toNat_add, this]
      norm_num
      omega
    have inS : Part (sp + (8#64 + word (64 - (n - z))), n - z) S :=
      (low.trans laxLow_range).trans job.frame.inside
    have source : Part (data + word (i + z), n - z) (data, body.length) :=
      Part.at_ (s := (data, body.length)) (word (i + z)) (n - z) (by
        rw [X86.Counts.value (by omega)]; dsimp only; omega)
    have callAway : Apart (callRange sp) (sp + 8#64, 64) :=
      SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (8#64, 64)) (by decide)
    have inPair : Part (sp + (8#64 + word (64 - (n - z))), n - z) (sp + 8#64, 64) := by
      have := Part.at_ (s := (sp + 8#64, 64)) (word (64 - (n - z))) (n - z) (by
        rw [X86.Counts.value (by omega)]; dsimp only; omega)
      rwa [BitVec.add_assoc] at this
    have callS : Part (callRange sp) S := job.frame.scratch (by decide) _ (by simp)
    refine transfer (sp := sp) (g := r1) (m := m1) (s := .copy) (rs := [S]) (news := [])
      (start := m1) (mine := mine) job.ses job.frame (by decide)
      ⟨pc2, rfl, link, hold1 2 (by simp), fun _ _ => rfl⟩ (by decide)
      (.inr ⟨rfl, (away.mono inS).mono_right source⟩) h.work .start ⟨S, by simp, callS⟩ dst src2
      count2 (by omega) (read.field (i + z) (n - z) (by omega)) ((away.mono callS).mono_right
        source)
      ⟨S, by simp, inS⟩ (callAway.mono_right inPair) ⟨S, by simp, inS⟩ ?_
    intro v site2 keep2 same _ _ _
    have h2 := h.step job keep2 fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl low
      · exact .inl (laxLow_slot _ _ (by decide))
    have hold2 : LaxHold g sp obj cell v.regs := fun j mem => by
      refine Eq.trans ?_ (hold1 j mem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | mem
      · exact site2.top.trans (hold1 2 (by simp)).symm
      · exact site2.kept j (by
          simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false]; omega)
    have eight : v.regs 8 = r0 8 := (site2.kept 8 (by simp [CoreSha.saved])).trans (keep 8 (by
      simp))
    rcases path with ⟨zero, left, pair⟩ | ⟨one, wide⟩
    · have new : FieldAt v.mem (sp + 8#64 + word (64 - (digitsAt body i n).length))
          (digitsAt body i n) := by
        rw [size, eq, BitVec.add_assoc]
        refine bytes.copied (by omega) fun j lt => same j lt
      refine job.measured (a := a) (b := digitsAt body i n) h2 hold2
        (.inl ⟨site2.pc, eight.trans zero⟩) left (size ▸ few) ?_ parsed next
      refine second_field (r := callRange sp) (size ▸ few) (compactField_length left) pair new ?_
        callAway
      rw [size, BitVec.add_assoc]
      exact keep2
    · refine job.zero h2 hold2 (.inr (.inl ⟨site2.pc, eight.trans one⟩)) ?_ next
      rw [parsed, ite_eq_right fun h => wide h.1.1]
  · rw [ite_eq_right few] at rest
    refine job.zero (u := ⟨pc1, r1, m1⟩) h hold1 (.inl rest) ?_ next
    rw [parsed, ite_eq_right fun h => few (size ▸ h.2.1)]

end BtcLean.Impl.ISA.RV64.CoreSpend
