import RattleSecondLength

/-!
  # Both integer length checks over one permitted slice

  The checker needs one fixed byte for the first length, a dynamic
  byte for the second, and the first tag if the sum matches. The two
  signed guards justify the dynamic address before the load executes.

  Checked claims:
  * The permitted slice supplies every intermediate read.
  * All four error paths and the next validation path have their
    exact endpoints, cycle counts and integer register states.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The two integer lengths and the first tag determine each subsequent
branch. The dynamic second length is used only after both bounds pass. -/
def InnerResult (n : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  let a := firstLength m r
  let b := secondLength a m r
  k = (if n ≤ a + 4 then 4 else if n ≤ a + 5 then 8 else if n = a + b + 6 then 16 else 14) ∧
  t.pc = btcdAMD64CheckSignatureEncodingBase +
    (if n ≤ a + 4 then 995 else if n ≤ a + 5 then 932 else
      if n ≠ a + b + 6 then 869 else if m (r 3 + 2) ≠ 2 then 806 else 179) ∧
  t.regs = (if n ≤ a + 5 then put (put r 6 (word a)) 8 (word a + if n ≤ a + 4 then 4 else 5)
    else put (put (put r 6 (word a)) 8 (word b)) 9 (word (a + b + 6))) ∧
  t.fsBase = fs ∧ t.mem = m

/-- A caller granting read permission only for the given body can run
both signed bounds, the indexed load, the sum test and the first tag
check without any further memory assumptions. -/
theorem signature_inner {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (size : r 1 = word n) (small : n < 2 ^ 63) (lo : 8 ≤ n)
    (span : UserSpan p.readable (r 3) n) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 105, r, f, m, fs⟩ (InnerResult n r m fs) := by
  have read : UserSpan p.readable (r 3 + 3) 1 := span.field 3 1 (by omega)
  apply (signature_first_length mapped ex size small read).thenRun
  rintro k ⟨pc, regs, flags, mem, base⟩ first
  have splitFirst := first
  obtain ⟨count, atPC, regsEq, fsEq, memEq⟩ := splitFirst
  dsimp only at atPC regsEq fsEq memEq
  subst k pc regs base mem
  by_cases noTag : n ≤ firstLength m r + 4
  · have noLength : n ≤ firstLength m r + 5 := by omega
    simp only [InnerResult, ite_eq_left noTag, ite_eq_left noLength]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  by_cases noLen : n ≤ firstLength m r + 5
  · simp only [InnerResult, ite_eq_right noTag, ite_eq_left noLen]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  have next := first.second_read (by simp only [ite_eq_right noTag, ite_eq_right noLen]) span
  simp only [InnerResult, ite_eq_right noTag, ite_eq_right noLen]
  let a := firstLength m r
  let u := put (put r 6 (word a)) 8 (word a + 5)
  have c : UserSpan p.readable (r 3 + 2) 1 := span.field 2 1 (by omega)
  refine (signature_second_length (r := u) mapped ex size small (a := a) rfl
    (firstLength_lt m r) next.2 (fun _ => c)).mono ?_
  rintro j t ⟨cycle, ip, gprs, thread, bytes⟩
  change j = (if n = a + secondLength a m r + 6 then 8 else 6) at cycle
  refine ⟨?_, ip, ?_, thread, bytes⟩
  · rw [cycle]
    unfold a
    split <;> rfl
  · rw [gprs]
    unfold u
    rw [overwrite_gpr]
    rfl

#assert_axioms signature_inner

end BtcLean.Impl.ISA.X86.Rattle
