import BtcLean.Impl.ISA.RV64.CoreLaxPair

/-!
  # The RV64 lax DER parser on any signature

  Checked claims:
  * The return value is one exactly if the reference lax parser accepts.
  * The result object then represents the two reference integers. They
    are both zero if one of them is not below the group order.
  * Only the result object and the stack below the caller change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open StackBlock (spots)
open X86.Eval.PubKey (FieldAt)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {mine : List (Word × Nat)} {k : Nat}
  {cell sp obj back data : Word} {g : Nat → Word} {u : State} {post : State → Prop}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {body l : List UInt8} {s i n c : Nat}

/-- The path from the first integer on. -/
theorem LaxJob.left (job : LaxJob p H lib S base cell sp obj back encode sig)
    (h : LaxMemory H S base mine k start sp obj (readLE base cell 8) back g u.mem)
    (hold : LaxHold g sp obj cell u.regs) (pc : u.pc = laxRule + 294)
    (bytes : SigBytes p u.mem data body) (read : Span p.readable data body.length)
    (away : Apart S (data, body.length)) (bound : body.length < 2 ^ 31) (src : u.regs 9 = data)
    (pos1 : u.regs 15 = word s) (count1 : u.regs 12 = word n) (pos2 : u.regs 22 = word i)
    (count2 : u.regs 23 = word c) (fit1 : s + n ≤ body.length) (fit2 : i + c ≤ body.length)
    (pair : FieldAt u.mem (sp + 8#64) (List.replicate 64 0))
    (parsed : Der.parseLax body = some (if ((digitsAt body s n).length ≤ 32 ∧
        natOfBytes (digitsAt body s n) < groupOrder) ∧
      ((digitsAt body i c).length ≤ 32 ∧ natOfBytes (digitsAt body i c) < groupOrder) then
        (natOfBytes (digitsAt body s n), natOfBytes (digitsAt body i c)) else (0, 0)))
    (next : LaxNext p lib sp obj back g sig body start post) : Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨⟨pc1, r1, m1⟩, path1, z, le, eq, mem, keep, rest⟩ :=
    laxLeft (job.ses.code h.work) bytes bound src pos1 count1 count2 (by omega) fit1
  dsimp only at *
  subst mem
  have hold1 : LaxHold g sp obj cell r1 := fun j mem => (keep j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega)).trans (hold j mem)
  have size := digits_length fit1 le eq
  refine .code path1 ?_
  by_cases few : n - z ≤ 32
  · rw [ite_eq_left few] at rest
    obtain ⟨pc2, link, dst, src2, count3⟩ := rest
    rw [show r0 21 = sp + 8#64 from hold 21 (by simp), BitVec.add_assoc] at dst
    have low : Part (sp + (8#64 + word (32 - (n - z))), n - z) (laxLow sp) := by
      refine laxLow_slot _ _ ?_
      have : (word (32 - (n - z))).toNat = 32 - (n - z) := X86.Counts.value (by omega)
      rw [BitVec.toNat_add, BitVec.toNat_add, this]
      norm_num
      omega
    have inS : Part (sp + (8#64 + word (32 - (n - z))), n - z) S :=
      (low.trans laxLow_range).trans job.frame.inside
    have source : Part (data + word (s + z), n - z) (data, body.length) :=
      Part.at_ (s := (data, body.length)) (word (s + z)) (n - z) (by
        rw [X86.Counts.value (by omega)]; dsimp only; omega)
    have callAway : Apart (callRange sp) (sp + 8#64, 64) :=
      SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (8#64, 64)) (by decide)
    have inPair : Part (sp + (8#64 + word (32 - (n - z))), n - z) (sp + 8#64, 64) := by
      have := Part.at_ (s := (sp + 8#64, 64)) (word (32 - (n - z))) (n - z) (by
        rw [X86.Counts.value (by omega)]; dsimp only; omega)
      rwa [BitVec.add_assoc] at this
    have callS : Part (callRange sp) S := job.frame.scratch (by decide) _ (by simp)
    refine transfer (sp := sp) (g := r1) (m := m1) (s := .copy) (rs := [S]) (news := [])
      (start := m1) (mine := mine) job.ses job.frame (by decide)
      ⟨pc2, rfl, link, hold1 2 (by simp), fun _ _ => rfl⟩ (by decide)
      (.inr ⟨rfl, (away.mono inS).mono_right source⟩) h.work .start ⟨S, by simp, callS⟩ dst src2
      count3 (by omega) (read.field (s + z) (n - z) (by omega))
      ((away.mono callS).mono_right source) ⟨S, by simp, inS⟩ (callAway.mono_right inPair)
      ⟨S, by simp, inS⟩ ?_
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
    have new : FieldAt v.mem (sp + 8#64 + word (32 - (digitsAt body s n).length))
        (digitsAt body s n) := by
      rw [size, eq, BitVec.add_assoc]
      exact bytes.copied (by omega) fun j lt => same j lt
    have pair2 := first_field (r := callRange sp) (size ▸ few) pair new
      (by rw [size, BitVec.add_assoc]; exact keep2) callAway
    have saves (j : Nat) (mem : j ∈ [9, 22, 23]) : v.regs j = r0 j := by
      refine (site2.kept j ?_).trans (keep j ?_) <;>
        simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢ <;> omega
    by_cases none : c = 0
    · subst none
      refine job.measured (a := digitsAt body s n) (b := []) h2 hold2
        (.inr ⟨site2.pc, (saves 23 (by simp)).trans count2⟩) (size ▸ few) (by simp) pair2 ?_ next
      simpa [digitsAt] using parsed
    · have bytes2 := bytes.changes keep2 (Clear.apart (r := (data, body.length)) fun r mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact away.mono inS
        · exact away.mono callS)
      obtain ⟨pc3, r3, m3⟩ := v
      obtain ⟨pc4, -, -⟩ := site2
      dsimp only at *
      subst pc4
      obtain ⟨⟨pc5, r5, m5⟩, path3, pc5, zero, keep5, mem5⟩ := laxBetween (r := r3)
        (job.ses.code h2.work) ((saves 23 (by simp)).trans count2) (by omega) (by omega)
      dsimp only at *
      subst mem5
      refine .code path3 (job.right (a := digitsAt body s n) (i := i) (n := c) h2
        (fun j mem => (keep5 j ?_).trans (hold2 j mem)) pc5 bytes2 read away bound
        ((keep5 9 (by simp)).trans ((saves 9 (by simp)).trans src))
        ((keep5 22 (by simp)).trans ((saves 22 (by simp)).trans pos2))
        ((keep5 23 (by simp)).trans ((saves 23 (by simp)).trans count2)) fit2 (by omega)
        (.inl ⟨zero, size ▸ few, pair2⟩) parsed next)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
  · rw [ite_eq_right few] at rest
    obtain ⟨one, pc2⟩ := rest
    by_cases none : c = 0
    · rw [ite_eq_left none] at pc2
      refine job.zero (u := ⟨pc1, r1, m1⟩) h hold1 (.inl pc2) ?_ next
      rw [parsed, ite_eq_right fun h => few (size ▸ h.1.1)]
    · rw [ite_eq_right none] at pc2
      exact job.right (u := ⟨pc1, r1, m1⟩) (a := digitsAt body s n) (i := i) (n := c) h hold1 pc2
        bytes read away bound ((keep 9 (by simp)).trans src) ((keep 22 (by simp)).trans pos2)
        ((keep 23 (by simp)).trans count2) fit2 (by omega) (.inr ⟨one, size ▸ few⟩) parsed next

/-- The lax DER parser agrees with the reference parser. -/
theorem parseLax (job : LaxJob p H lib S base cell sp obj back encode sig)
    (work : HeapWork H S base u.mem mine k)
    (call : Calling (sp + 160#64) g start laxRule back u) (dst : u.regs 10 = obj)
    (src : u.regs 11 = data) (len : u.regs 12 = word body.length) (bound : body.length < 2 ^ 31)
    (read : Span p.readable data body.length) (away : Apart S (data, body.length))
    (bytes : ShaReply.argument u.mem data (word body.length) = body)
    (next : LaxNext p lib sp obj back g sig body u.mem post) : Served p lib post u := by
  obtain ⟨pc0, link, top, kept⟩ : u.pc = laxRule + 0 ∧ u.regs 1 = back ∧
      u.regs 2 = sp + 160#64 ∧ ∀ j ∈ CoreSha.saved, u.regs j = g j :=
    ⟨call.pc.trans (BitVec.add_zero _).symm, call.link, call.top, call.kept⟩
  obtain ⟨pc, r0, m0⟩ := u
  dsimp only at *
  subst pc0
  have ks := job.held.session job.ses work
  obtain ⟨u1, path1, low, call1, a0, a1, a2, keep1, saved1⟩ := laxEnter ks.linked
    (job.frame.room job.ses) top kept link (ks.frame job.frame) ks.secp
    (ks.entryAway.mono job.frame.inside).reads (ks.slotAway.mono job.frame.inside).reads
  have h1 : LaxMemory H S base mine k m0 sp obj (readLE base cell 8) back g
      (X86.Eval.PubKey.cleared low (sp + 8#64)) := by
    refine ⟨job.frame.changes work keep1 (by decide), saved1, keep1.parts fun r mem => ?_⟩
    obtain rfl : r = (sp + 8, 152) := by simpa [spots] using mem
    exact ⟨_, List.mem_cons_self, laxRange_slot _ _ (by decide)⟩
  refine .code path1 (job.compact h1 call1 (by decide) a0 (a1.trans dst) a2
    fun u2 _ site2 h2 pair2 _ _ => ?_)
  rw [cleared_zero] at pair2
  have pair : FieldAt u2.mem (sp + 8#64) (List.replicate 64 0) := fun j lt =>
    slice_byte (bytes := List.replicate 64 0) pair2 lt
  have bytes2 := (sigBytes read bytes).changes h2.trail
    (Clear.apart (r := (data, body.length)) fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact away.mono job.frame.inside
      · exact away.mono job.objStack)
  obtain ⟨pc2, r2, m2⟩ := u2
  obtain ⟨pc3, top3, kept3⟩ := site2
  dsimp only at *
  subst pc3
  have hold2 : LaxHold g sp obj cell r2 := fun j mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact top3
    all_goals first
      | exact kept3 _ (by simp [CoreSha.saved])
      | exact (kept3 _ (by simp [CoreSha.saved])).trans dst
  have eight : r2 8 = word body.length := (kept3 8 (by simp [CoreSha.saved])).trans len
  have nine : r2 9 = data := (kept3 9 (by simp [CoreSha.saved])).trans src
  obtain ⟨u3, path3, ⟨none, pc4, zero, keep4, mem4⟩ | ⟨s, n, i, c, fit1, fit2, parsed, pc4, pos1,
    count1, pos2, count2, keep4, mem4⟩⟩ :=
    laxHeaders (job.ses.code h2.work) bytes2 bound eight nine
  · refine .code path3 (job.done (mem4 ▸ h2) pc4 (fun j mem => ?_) ?_ next)
    · refine (keep4 j ?_).trans (hold2 j mem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
    · unfold LaxAnswer
      rw [none]
      exact zero
  · rw [laxValues_digits (x := digitsAt body s n) (y := digitsAt body i c) rfl rfl] at parsed
    refine .code path3 (job.left (s := s) (n := n) (i := i) (c := c) (mem4 ▸ h2) (fun j mem => ?_)
      pc4 (mem4 ▸ bytes2) read away bound ((keep4 9 (by simp)).trans nine) pos1 count1 pos2 count2
      fit1 fit2 (mem4 ▸ pair) parsed next)
    refine (keep4 j ?_).trans (hold2 j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    omega

end BtcLean.Impl.ISA.RV64.CoreSpend
