import BtcLean.Impl.ISA.X86.EvalCheckerSize

/-!
  # Connecting the checker blocks to the independent key shape

  The observed key endpoint supplies the total size. The method has
  one immediate failure edge for unsupported tags and one edge for
  recognized tags whose size is inconsistent with this difference.

  Checked claims:
  * A nonempty key reaches +91 exactly when the shape check fails.
  * At +122 the measured length and both size registers agree.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The measured endpoints and the observed first byte select +91
on rejection or +122 with the correct copy length on success. -/
theorem shape (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (tag : UInt8) (val : m (r 6) = tag.toBitVec) (read : UserSpan p.readable (r 6) 1)
    (ver : r 8 = 0) (diff : r 0 - r 6 = word n) (pos : 0 < n) (bound : n ≤ 520) :
    CheckedArrives p ⟨base + 54, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n = Spend.keySize tag then 122 else 91) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 5 = r 5 ∧ t.regs 4 = r 4 ∧
      t.regs 6 = r 6 ∧ t.regs 12 = r 12 ∧ t.regs 3 = r 7 ∧ t.regs 14 = r 1 ∧ t.regs 13 = 0 ∧
      (n = Spend.keySize tag → t.regs 0 = word n ∧ t.regs 1 = word n ∧ t.regs 2 = word n)) := by
  obtain ⟨loc, a, steps, pc, tls, mem, stop, beginKey, bp, rsp, sig, obj, script, zero⟩ :=
    select (r := r) (f := f) (fs := fs) code ex tag val read ver
  by_cases invalid : Spend.keySize tag = 0
  · have ne : n ≠ Spend.keySize tag := by omega
    rw [keyRoute, invalid, ite_eq_right (by decide), ite_eq_right (by decide)] at pc
    rw [ite_eq_right ne]
    exact ⟨loc, a, steps, pc, tls, mem, bp, rsp, beginKey, sig, obj, script, zero,
      fun e => (ne e).elim⟩
  have mapped := preserve steps code ex
  obtain ⟨_, b, path, site, thread, same, expected, count, keep⟩ :=
    expectedSize (r := a.regs) (f := a.flags) (fs := a.fsBase) mapped ex tag invalid
  rw [← pc] at path
  have first : CheckedTrace p a b := path
  obtain ⟨_, t, trace, next, fs', heap, size, live⟩ :=
    measure (r := b.regs) (f := b.flags) (fs := b.fsBase) (preserve first mapped ex) ex
  rw [← site] at trace
  have actual : b.regs 0 - b.regs 6 = word n := by
    rw [keep 0 (by decide), keep 6 (by decide), stop, beginKey, diff]
  have equal : b.regs 1 = b.regs 0 - b.regs 6 ↔ n = Spend.keySize tag := by
    rw [expected, actual]
    have small : Spend.keySize tag < 2 ^ 64 := by
      unfold Spend.keySize
      split_ifs <;> decide
    rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega), eq_comm]
  rw [if_congr equal rfl rfl] at next
  have held : ∀ j, j ∈ [3, 4, 5, 6, 12, 13, 14] → t.regs j = a.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact (live j (by omega)).trans (keep j (List.mem_cons_of_mem _ (by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hj)))
  refine ⟨loc, t, steps.trans (first.trans trace), next, fs'.trans (thread.trans tls),
    heap.trans (same.trans mem), (held 5 (by decide)).trans bp, (held 4 (by decide)).trans rsp,
    (held 6 (by decide)).trans beginKey, (held 12 (by decide)).trans sig,
    (held 3 (by decide)).trans obj, (held 14 (by decide)).trans script,
    (held 13 (by decide)).trans zero, ?_⟩
  intro ok
  rw [live 1 (by decide), live 2 (by decide), count, equal.mpr ok, size, actual]
  exact ⟨rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
