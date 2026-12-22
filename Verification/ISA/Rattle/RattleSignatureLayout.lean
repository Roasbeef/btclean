import RattleSignatureInner

/-!
  # Physical execution from the receiver read to the integer data

  Start the pinned x86-64 checker at the receiver load. When the
  flag and header checks select the first integer, run both length
  guards and the indexed byte load on that same slice.

  Checked claims:
  * The receiver and a conditionally readable input suffice for all paths.
  * Every run reaches the observed branch in the same number of cycles
    on each tested CPU, for every initial arithmetic flag setting.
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

/-- Reaching the first integer check requires an enabled flag, both
size bounds and correct tag and length bytes. The slice and its memory
are unchanged on that path. -/
theorem HeaderRead.continue_at {n k : Nat} {t : State} (h : HeaderRead n r m fs k t)
    (next : t.pc = btcdAMD64CheckSignatureEncodingBase + 105) :
    checksHeader (withFlags m r 2) ∧ 8 ≤ n ∧ n ≤ 72 ∧ m (r 3) = 0x30 ∧
      (m (r 3 + 1)).zeroExtend 64 = r 1 - 2 ∧
      k = flagCycles (withFlags m r 2) + 12 + 1 ∧
      t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧ t.mem = m ∧ t.fsBase = fs := by
  obtain ⟨_, rfl, header⟩ := h
  unfold SignaturePrefix at header
  split at header
  · rename_i enabled
    obtain ⟨j, rfl, count, pc, regs, thread, mem⟩ := header
    rw [next] at pc
    split at pc
    · exact absurd pc (by decide)
    rename_i lo
    split at pc
    · exact absurd pc (by decide)
    rename_i hi
    split at pc
    · exact absurd pc (by decide)
    rename_i tag
    split at pc
    · exact absurd pc (by decide)
    rename_i length
    have good := not_not.mp tag
    simp only [ite_eq_right lo, ite_eq_right hi, ite_eq_left good] at count
    have lower : 8 ≤ n := by omega
    have upper : n ≤ 72 := by omega
    simp only [lower, upper, good, true_and, ↓reduceIte] at regs
    rw [regs, count]
    exact ⟨enabled, lower, upper, good, not_not.mp length, rfl, rfl, rfl, mem, thread⟩
  · have pc := header.2.1
    rw [next] at pc
    exact absurd pc (by decide)

/-- A prefix finishes at its first failed guard, at the disabled
epilogue, or after both lengths and the first integer tag pass. -/
def LayoutResult (n : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  ∃ j u, HeaderRead n r m fs j u ∧
    if u.pc = btcdAMD64CheckSignatureEncodingBase + 105 then
      ∃ l, k = j + l ∧ InnerResult n u.regs m fs l t
    else k = j ∧ t = u

/-- From the verification flag load, every enabled path of admissible
length checks only bytes in the given slice. The other paths need no
signature bytes. -/
theorem signature_layout {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (access : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) n) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, f, m, fs⟩ (LayoutResult n r m fs) := by
  have tag : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) 1 := by
    intro gate lo hi
    have sub := (access gate lo hi).field 0 1 (by omega)
    simpa using sub
  have len : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 →
      m (r 3) = 0x30 → UserSpan p.readable (r 3 + 1) 1 := by
    intro gate lo hi _
    exact (access gate lo hi).field 1 1 (by omega)
  have start := signature_receiver (f := f) (fs := fs) mapped ex receiver aligned size small tag len
  obtain ⟨entry, j, u, path, run, head⟩ := start
  by_cases next : u.pc = btcdAMD64CheckSignatureEncodingBase + 105
  · obtain ⟨gate, lo, hi, _, _, _, ptr, count, mem, base⟩ := head.continue_at next
    have span := access gate lo hi
    rw [← ptr] at span
    have inner := signature_inner (f := u.flags) (fs := fs) mapped ex (count.trans size) small lo span
    have atU : Segment p u (InnerResult n u.regs m fs) := by
      have eq : (⟨btcdAMD64CheckSignatureEncodingBase + 105, u.regs, u.flags, m, fs⟩ : State) = u := by
        rw [← next, ← mem, ← base]
      exact eq ▸ inner
    obtain ⟨_, l, t, after, last, done⟩ := atU
    refine ⟨entry, j + l, t, path.trans after, run.append last, j, u, head, ?_⟩
    rw [ite_eq_left next]
    exact ⟨l, rfl, done⟩
  · refine ⟨entry, j, u, path, run, j, u, head, ?_⟩
    rw [ite_eq_right next]
    exact ⟨rfl, rfl⟩

/-- The complete length and tag prefix runs from a concrete register
and physical-memory witness for every admissible input and CPU choice. -/
theorem btcd_signature_layout {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (access : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) n) :
    ConcreteSegment p ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, .unknown, m, fs⟩
      (LayoutResult n r m fs) :=
  (signature_layout mapped ex receiver aligned size small access).concrete rfl

#assert_axioms HeaderRead.continue_at
#assert_axioms signature_layout
#assert_axioms btcd_signature_layout

end BtcLean.Impl.ISA.X86.Rattle
