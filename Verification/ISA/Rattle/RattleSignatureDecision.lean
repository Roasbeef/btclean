import RattleSignatureLayout

/-!
  # Exact condition for reaching the first integer content checks

  Offset 179 follows the flag and length checks. Its predecessor
  paths determine a predicate directly over the original byte array.
  The final encoding verdict still depends on the later checks.

  Checked claims:
  * The next stage is reached if and only if every preceding guard passes.
  * It takes 29 cycles plus the flag-selection cycles from offset 23.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open _root_.X86.Decode (Dialect)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The three flag bits enable the checker, and the outer DER header
has a permitted size, a sequence tag and a matching length. -/
def HeaderPass (n : Nat) (r : Nat → Word) (m : Memory) : Prop :=
  checksHeader (withFlags m r 2) ∧ 8 ≤ n ∧ n ≤ 72 ∧ m (r 3) = 0x30 ∧
    (m (r 3 + 1)).zeroExtend 64 = r 1 - 2

/-- The first length leaves room for the second, the lengths account
for the whole body and byte two contains an integer tag. -/
def InnerPass (n : Nat) (r : Nat → Word) (m : Memory) : Prop :=
  let a := firstLength m r
  a + 5 < n ∧ n = a + secondLength a m r + 6 ∧ m (r 3 + 2) = 2

variable {n k : Nat} {t : State}

/-- Passing the header checks forces the first integer length check.
Conversely, reaching that check means the entire outer header passed. -/
theorem HeaderRead.continue_iff (h : HeaderRead n r m fs k t) :
    t.pc = btcdAMD64CheckSignatureEncodingBase + 105 ↔ HeaderPass n r m := by
  constructor
  · intro next
    obtain ⟨gate, lo, hi, tag, enc, _⟩ := h.continue_at next
    exact ⟨gate, lo, hi, tag, enc⟩
  rintro ⟨gate, lo, hi, tag, enc⟩
  obtain ⟨_, _, header⟩ := h
  unfold SignaturePrefix at header
  rw [ite_eq_left gate] at header
  obtain ⟨_, _, _, pc, _⟩ := header
  have first : m (withFlags m r 3) = 0x30 := tag
  have second : (m (withFlags m r 3 + 1)).zeroExtend 64 = withFlags m r 1 - 2 := enc
  rw [ite_eq_right (by omega : ¬n < 8), ite_eq_right (by omega : ¬72 < n),
    ite_eq_right (not_not.mpr first), ite_eq_right (not_not.mpr second)] at pc
  exact pc

private theorem not_inner (h : HeaderRead n r m fs k t) :
    t.pc ≠ btcdAMD64CheckSignatureEncodingBase + 179 := by
  obtain ⟨_, _, header⟩ := h
  unfold SignaturePrefix at header
  intro endAt
  split at header
  · obtain ⟨_, _, _, pc, _⟩ := header
    rw [endAt] at pc
    split_ifs at pc <;> exact absurd pc (by decide)
  · have pc := header.2.1
    rw [endAt] at pc
    exact absurd pc (by decide)

/-- The second stage reaches the first integer data if and only if
the index, total and tag checks pass. Success takes sixteen cycles. -/
theorem InnerResult.continue_iff (h : InnerResult n r m fs k t) :
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 179 ↔ InnerPass n r m) ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 179 → k = 16) := by
  obtain ⟨count, pc, _⟩ := h
  rw [pc]
  unfold InnerPass
  split_ifs at * <;> simp_all
  omega

/-- Starting at the receiver load, reaching the first integer data
is equivalent to the exact flag and byte predicate. Every such path
takes 29 cycles plus those of the flag tests. -/
theorem LayoutResult.continue_iff (h : LayoutResult n r m fs k t) :
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 179 ↔ HeaderPass n r m ∧ InnerPass n r m) ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 179 →
      k = flagCycles (withFlags m r 2) + 29) := by
  obtain ⟨j, u, header, result⟩ := h
  split at result
  · rename_i next
    obtain ⟨_, rfl, inner⟩ := result
    obtain ⟨_, _, _, _, _, count, ptr, _⟩ := header.continue_at next
    have same : InnerPass n u.regs m = InnerPass n r m := by
      simp only [InnerPass, firstLength, secondLength, ptr]
    obtain ⟨iff, cycles⟩ := inner.continue_iff
    rw [same] at iff
    simp only [header.continue_iff.mp next, true_and]
    refine ⟨iff, fun reach => ?_⟩
    rw [count, cycles reach]
  · rename_i stop
    obtain ⟨_, rfl⟩ := result
    have fail := header.continue_iff.not.mp stop
    exact ⟨⟨fun pc => (not_inner header pc).elim, fun pass => (fail pass.1).elim⟩,
      fun pc => (not_inner header pc).elim⟩

/-- All paths in the observed prefix preserve the user byte array. -/
theorem LayoutResult.memory (h : LayoutResult n r m fs k t) : t.mem = m := by
  obtain ⟨_, _, header, result⟩ := h
  split at result
  · obtain ⟨_, _, _, _, _, _, mem⟩ := result
    exact mem
  · obtain ⟨_, rfl⟩ := result
    obtain ⟨_, _, h⟩ := header
    unfold SignaturePrefix at h
    split at h
    · obtain ⟨_, _, _, _, _, _, mem⟩ := h
      exact mem
    exact h.2.2.2.2

/-- At the processor interface, the instruction pointer selects the next
content check exactly when the flag, bound, sum and tag predicates hold.
Every path preserves byte memory. This works for every starting assignment
of processor flags and every page-aligned physical bias. -/
theorem btcd_signature_decision
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (access : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) n) :
    let s : State := ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, .unknown, m, fs⟩
    ∃ count, ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
      ∀ flags : _root_.X86.Flags,
        let observed := fun out (q : Regs) =>
          Backs bias out m ∧
          (q.rip = btcdAMD64CheckSignatureEncodingBase + 179 ↔ HeaderPass n r m ∧ InnerPass n r m) ∧
          (q.rip = btcdAMD64CheckSignatureEncodingBase + 179 →
            count = flagCycles (withFlags m r 2) + 29)
        RamRun bias observed (ramImage bias m) (cycles d.cpu count (entryRegs s flags)) ∧
          ∃ ram q, observed ram q := by
  obtain ⟨count, last, _, result, run⟩ :=
    btcd_signature_layout (fs := fs) mapped ex receiver aligned size small access
  intro s
  refine ⟨count, ?_⟩
  intro d bias dial page flags observed
  have execution : RamRun bias observed (ramImage bias m)
      (cycles d.cpu count (entryRegs s flags)) := by
    apply (run dial page flags).1.mono
    intro out q done
    obtain ⟨back, _, _, ip, _⟩ := done
    unfold observed
    rw [ip]
    exact ⟨result.memory ▸ back, result.continue_iff⟩
  exact ⟨execution, execution.result⟩

#assert_axioms LayoutResult.memory
#assert_axioms btcd_signature_decision
#assert_axioms HeaderRead.continue_iff
#assert_axioms InnerResult.continue_iff
#assert_axioms LayoutResult.continue_iff

end BtcLean.Impl.ISA.X86.Rattle
