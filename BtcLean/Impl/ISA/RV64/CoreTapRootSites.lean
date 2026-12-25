import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.CoreTapRootFrame
import BtcLean.Impl.ISA.RV64.HasherCall
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The blocks of RV64 ComputeTaprootMerkleRoot

  Checked claims:
  * Each pass of the loop calls ComputeTapbranchHash for one hash of the path
    and copies the result back.
  * The loop ends after the last hash of the path.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard dst control : Word} {m : Memory}
  {rs : List (Word × Nat)} {g r : Nat → Word} {t : State} {k : Nat}

/-- The live registers before level `j` of the path. S0 is the address of
its hash and S1 is the end of the path. -/
def loop (g : Nat → Word) (sp cell control : Word) (k j : Nat) : Nat → Word :=
  fun i => if i = 8 then control + word (33 + 32 * j)
    else if i = 9 then control + word (33 + 32 * k)
    else if i = 18 then g 10 else if i = 19 then sp else if i = 20 then cell else g i

/-- The call of ComputeTapbranchHash for level `j`. It has the hash so far
and the next hash of the path. The result goes to the frame. -/
def Turn (r : Nat → Word) (sp cell control : Word) (k j : Nat) (mem : Memory) (u : State) : Prop :=
  u.pc = coreRV64ComputeTapbranchHashBase ∧ u.mem = mem ∧ u.regs 1 = here + 128#64 ∧
    u.regs 2 = sp ∧ (∀ i ∈ saved, u.regs i = loop r sp cell control k j i) ∧ u.regs 10 = sp ∧
    u.regs 11 = r 10 ∧ u.regs 12 = 32#64 ∧ u.regs 13 = control + word (33 + 32 * j) ∧
    u.regs 14 = 32#64

/-- A leaf without siblings is the root. Otherwise the loop starts with
the first hash of the path. -/
theorem headSite (h : Point routine sp m rs (early r cell (word k)) 80#64 t)
    (env : Env routine p sp t.mem) (small : k ≤ 128)
    (at_ : readLE t.mem (sp + 32#64) 8 = control) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧
      if k = 0 then Point routine sp m rs (early r cell (word k)) 152#64 u
      else Turn r sp cell control k 0 t.mem u) := by
  rv_tap_open h env t here coreRV64ComputeTaprootMerkleRoot as q mem top kept change code ex
  have r9 : q 9 = word k := kept 9 (by decide)
  replace at_ : readLE mem (sp + 32) 8 = control := at_
  rv_window code ex
  have le : word k ≤ 128#64 := by
    rw [BitVec.le_def, word, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans small
  have narrow : BitVec.signExtend 64 (BitVec.truncate 32 (word k)) = word k := by
    generalize word k = x at le ⊢
    bv_decide
  rw [r9, narrow]
  by_cases zero : k = 0
  · subst zero
    have hit : (word 0 == 0) = true := by decide
    simp only [hit, ↓reduceIte]
    exact ⟨_, .refl, rfl, rfl, top, by rv_saved kept, change⟩
  have miss : (word k == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [word, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] at this
    omega
  simp only [miss, zero, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  simp only [top]
  have end_ : BitVec.signExtend 64 (BitVec.truncate 32 (q 9 + -1)) <<< 32 >>> 27 +
      (readLE mem (sp + 32) 8 + 65) = control + word (33 + 32 * k) := by
    have shift : BitVec.signExtend 64 (BitVec.truncate 32 (word k + -1)) <<< 32 >>> 27 =
        (word k <<< 5) - 32 := by
      have one : 1#64 ≤ word k := by
        rw [BitVec.le_def, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      generalize word k = x at le one ⊢
      bv_decide
    have times : word k <<< 5 = word (32 * k) := by
      rw [word, word, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm, BitVec.ofNat_mul]
      rfl
    have sum : word (33 + 32 * k) = 33 + word (32 * k) := by
      rw [word, word, BitVec.ofNat_add]
      rfl
    rw [r9, shift, times, at_, sum]
    generalize word (32 * k) = x
    bv_decide
  refine ⟨env.get (by decide), _, .refl, rfl, rfl, rfl, rfl, top, ?_, rfl,
    kept 18 (by decide), rfl, congrArg (· + 33) at_, rfl⟩
  have old (i : Nat) (mem : i ∈ saved) (no : i ∉ [8, 9, 18, 19, 20]) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    simpa [early, no] using kept i mem
  refine saved_all.mpr ?_
  exact ⟨old 3 (by decide) (by decide), old 4 (by decide) (by decide), congrArg (· + 33) at_, end_,
    kept 18 (by decide), rfl, kept 20 (by decide), old 21 (by decide) (by decide),
    old 22 (by decide) (by decide), old 23 (by decide) (by decide),
    old 24 (by decide) (by decide), old 25 (by decide) (by decide),
    old 26 (by decide) (by decide), old 27 (by decide) (by decide)⟩

/-- The new hash is passed to memcpy. -/
theorem copySite {j : Nat} (h : Point routine sp m rs (loop r sp cell control k j) 128#64 t)
    (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u =>
      Call routine .copy sp (loop r sp cell control k (j + 1)) t.mem (r 10) 148#64 u ∧
        u.regs 11 = sp ∧ u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTaprootMerkleRoot as q mem top kept change code ex
  have r8 : q 8 = control + word (33 + 32 * j) := kept 8 (by decide)
  have r18 : q 18 = r 10 := kept 18 (by decide)
  have r19 : q 19 = sp := kept 19 (by decide)
  rv_window code ex
  refine ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, r18, ?_⟩, r19, rfl⟩
  have next : q 8 + 32 = loop r sp cell control k (j + 1) 8 := by
    change q 8 + word 32 = control + word (33 + 32 * (j + 1))
    rw [r8, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
    rfl
  have old (i : Nat) (mem : i ∈ saved) (no : i ≠ 8) :
      q i = loop r sp cell control k (j + 1) i := by
    rw [kept i mem]
    simp only [loop, no, ↓reduceIte]
  refine saved_all.mpr ?_
  exact ⟨old 3 (by decide) (by decide), old 4 (by decide) (by decide), next,
    old 9 (by decide) (by decide), old 18 (by decide) (by decide), old 19 (by decide) (by decide),
    old 20 (by decide) (by decide), old 21 (by decide) (by decide), old 22 (by decide) (by decide),
    old 23 (by decide) (by decide), old 24 (by decide) (by decide), old 25 (by decide) (by decide),
    old 26 (by decide) (by decide), old 27 (by decide) (by decide)⟩

/-- The loop ends after the last hash of the path. Otherwise it goes on with
the next one. -/
theorem backSite {j : Nat} (h : Point routine sp m rs (loop r sp cell control k (j + 1)) 148#64 t)
    (env : Env routine p sp t.mem) (small : k ≤ 128) (more : j < k) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧
      if j + 1 = k then Point routine sp m rs (loop r sp cell control k (j + 1)) 152#64 u
      else Turn r sp cell control k (j + 1) t.mem u) := by
  rv_tap_open h env t here coreRV64ComputeTaprootMerkleRoot as q mem top kept change code ex
  have r8 : q 8 = control + word (33 + 32 * (j + 1)) := kept 8 (by decide)
  have r9 : q 9 = control + word (33 + 32 * k) := kept 9 (by decide)
  rv_window code ex
  have test : (q 8 != q 9) = !decide (j + 1 = k) := by
    rw [r8, r9]
    by_cases last : j + 1 = k
    · simp [last]
    simp only [last, decide_false, Bool.not_false, bne_iff_ne]
    intro eq
    have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp eq)
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  rw [test]
  by_cases last : j + 1 = k
  · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, rfl, top, by rw [last] at kept; exact kept, change⟩
  · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
    rv_window code ex
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, top, by rv_saved kept, kept 19 (by decide),
      kept 18 (by decide), rfl, r8, rfl⟩

/-- With the guard intact the routine continues at the epilogue. -/
private theorem check (h : Point routine sp m rs g 152#64 t) (env : Env routine p sp t.mem)
    (own : readLE t.mem (sp + 88#64) 8 = guard) (global : g 20 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 164#64 u ∧ u.mem = t.mem) := by
  rv_tap_open h env t here coreRV64ComputeTaprootMerkleRoot as r mem top kept change code ex
  replace own : readLE mem (sp + 88) 8 = guard := own
  have r20 : r 20 = cell := (kept 20 (by decide)).trans global
  rv_window code ex
  simp only [top, r20, own, same]
  refine ⟨env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The epilogue returns the result pointer to the caller. -/
private theorem leave (h : Point routine sp m rs g 164#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1) (to_ : g 18 = dst)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 144#64 ∧
      u.regs 10 = dst ∧ ∀ j ∈ saved, u.regs j = r j) := by
  rv_tap_open h env t here coreRV64ComputeTaprootMerkleRoot as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p here coreRV64ComputeTaprootMerkleRoot.size) :=
    Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 6 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s4, s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ table.map Prod.snd) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl,
    (kept 18 (by decide)).trans to_, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- From the guard check the routine returns to the caller. -/
theorem finish (h : Point routine sp m rs g 152#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (global : g 20 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (to_ : g 18 = dst)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 144#64 ∧
      u.regs 10 = dst ∧ ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨u, path, pt, mem⟩ := check h env held.guard global live same
  obtain ⟨before, v, more, -, last, pc, vmem, top, out, regs⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even to_ rest
  exact ⟨v, path.trans (more.tail last), pc, vmem.trans mem, top, out, regs⟩

end BtcLean.Impl.ISA.RV64.CoreTapRoot
