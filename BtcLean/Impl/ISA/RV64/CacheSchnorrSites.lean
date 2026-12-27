import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.CacheSchnorrFrame
import BtcLean.Impl.ISA.RV64.HasherCall
import BtcLean.Impl.ISA.RV64.WitnessHashPair
import BtcLean.Impl.ISA.RangeOffsets
import BtcLean.Impl.ISA.StoreSwap

/-!
  # The blocks of RV64 ComputeEntrySchnorr

  Checked claims:
  * The salted context is copied and the signature hash is passed to Write.
  * The second Write receives the 32 bytes of the key.
  * The third Write receives the bytes of the signature.
  * The entry is passed to Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CacheSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open CoreTap (word_ skip)
open Core.Sha (seeded contextWords)
open Eval.WitnessHash (aligned_add saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard dst place : Word} {m : Memory}
  {rs : List (Word × Nat)} {g r : Nat → Word} {t : State}

/-- The third store of a round can be the first one. -/
private theorem rotate {x y z u v w : Word} (one : SlotsApart (x, 8) (z, 8))
    (two : SlotsApart (y, 8) (z, 8)) :
    storeLE 8 (storeLE 8 (storeLE 8 m (sp + x) u) (sp + y) v) (sp + z) w =
      storeLE 8 (storeLE 8 (storeLE 8 m (sp + z) w) (sp + x) u) (sp + y) v := by
  rw [← store_swap two.spots, ← store_swap one.spots]

/-- The salted context is copied. The signature hash is passed to Write. -/
theorem copySite (h : Point routine sp m rs (live r cell) 42#64 t)
    (env : Env routine p sp t.mem) (source : Foreign routine p sp (place + 104#64) 104)
    (even : place.toNat % 8 = 0)
    (args : t.regs 10 = sp + 16#64 ∧ t.regs 11 = r 12 ∧ t.regs 14 = place + 104#64 ∧
      t.regs 16 = place) :
    CheckedArrives p t (fun u =>
      Call routine .write sp (live r cell) (seeded t.mem sp 16#64 (place + 104#64))
        (sp + 16#64) 102#64 u ∧ u.regs 11 = r 12 ∧ u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeEntrySchnorr as q mem top kept change code ex
  replace args : q 10 = sp + 16#64 ∧ q 11 = r 12 ∧ q 14 = place + 104#64 ∧ q 16 = place := args
  obtain ⟨a0, a1, a4, a6⟩ := args
  have w (o k : Nat) (fit : o + 8 ≤ 104) (sum : 104 + o = k) (mod : k % 8 = 0) (small : k < 256) :
      DataAccess p.readable (place + BitVec.ofNat 64 k) 8 ∧
        Foreign routine p sp (place + BitVec.ofNat 64 k) 8 := by
    have := source.field o 8 fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, sum] at this
    exact ⟨this.load even ⟨by rw [BitVec.toNat_ofNat]; omega, rfl⟩, this⟩
  have w0 := w 0 104 (by decide) rfl rfl (by decide)
  have w1 := w 8 112 (by decide) rfl rfl (by decide)
  have w2 := w 16 120 (by decide) rfl rfl (by decide)
  have w3 := w 24 128 (by decide) rfl rfl (by decide)
  have w4 := w 32 136 (by decide) rfl rfl (by decide)
  have w5 := w 40 144 (by decide) rfl rfl (by decide)
  have w6 := w 48 152 (by decide) rfl rfl (by decide)
  have w7 := w 56 160 (by decide) rfl rfl (by decide)
  have w8 := w 64 168 (by decide) rfl rfl (by decide)
  have w9 := w 72 176 (by decide) rfl rfl (by decide)
  have w10 := w 80 184 (by decide) rfl rfl (by decide)
  have w11 := w 88 192 (by decide) rfl rfl (by decide)
  have w12 := w 96 200 (by decide) rfl rfl (by decide)
  have more (a b : Word) (ne : a ≠ b) : (place + a != place + b) = true := by
    simpa using ne
  rv_window code ex
  simp only [a0, a4, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨w1.1, w2.1, w3.1, w0.1, ?_⟩
  rv_store env code ex here coreRV64ComputeEntrySchnorr with
    [a0, a4, a6, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [a4, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
    more 136#64 200#64 (by decide), ↓reduceIte, BitVec.reduceNeg]
  rv_window code ex
  refine ⟨w5.1, w6.1, w7.1, w4.1, ?_⟩
  simp (disch := decide) only [skip w4.2, skip w5.2, skip w6.2, skip w7.2]
  rv_store env code ex here coreRV64ComputeEntrySchnorr with
    [a0, a4, a6, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd,
    more 168#64 200#64 (by decide), ↓reduceIte, BitVec.reduceNeg]
  rv_window code ex
  refine ⟨w9.1, w10.1, w11.1, w8.1, ?_⟩
  simp (disch := decide) only [skip w8.2, skip w9.2, skip w10.2, skip w11.2]
  rv_store env code ex here coreRV64ComputeEntrySchnorr with
    [a0, a4, a6, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  refine ⟨w12.1, ?_⟩
  simp (disch := decide) only [skip w12.2]
  rv_store env code ex here coreRV64ComputeEntrySchnorr with
    [a0, a4, a6, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨_, .refl, ⟨rfl, ?_, top, rfl, a0, ?_⟩, a1, rfl⟩
  · simp only [seeded, contextWords, List.foldl_cons, List.foldl_nil,
      BitVec.add_zero, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
    rw [rotate (z := 16#64) (by decide) (by decide), rotate (z := 48#64) (by decide) (by decide),
      rotate (z := 80#64) (by decide) (by decide)]
  · rv_saved kept

/-- The key is passed to Write. -/
theorem keySite {key : Word} (h : Point routine sp m rs g 102#64 t)
    (ctx : t.regs 10 = sp + 16#64) (at_ : g 9 = key) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + 16#64) 116#64 u ∧
      u.regs 11 = key ∧ u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeEntrySchnorr as r mem top kept change code ex
  have r9 : r 9 = key := (kept 9 (by decide)).trans at_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, ctx, by rv_saved kept⟩, r9, rfl⟩

/-- The signature is passed to Write. -/
theorem sigSite {data len : Word} (h : Point routine sp m rs g 116#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 10 = sp + 16#64)
    (first : readLE t.mem (sp + 0#64) 8 = data) (last : readLE t.mem (sp + 8#64) 8 = len) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + 16#64) 128#64 u ∧
      u.regs 11 = data ∧ u.regs 12 = len) := by
  rv_tap_open h env t here coreRV64ComputeEntrySchnorr as r mem top kept change code ex
  replace first : readLE mem (sp + 0#64) 8 = data := first
  replace last : readLE mem (sp + 8#64) 8 = len := last
  rw [BitVec.add_zero] at first
  rv_window code ex
  have low := env.get (o := 0#64) (n := 8) (by decide)
  rw [BitVec.add_zero] at low
  simp only [top, BitVec.ofNat_eq_ofNat, first, last]
  exact ⟨env.get (by decide), low, _, .refl, ⟨rfl, rfl, top, rfl, ctx, by rv_saved kept⟩,
    rfl, rfl⟩

/-- The entry is passed to Finalize. -/
theorem finalSite (h : Point routine sp m rs g 128#64 t) (env : Env routine p sp t.mem)
    (ctx : t.regs 10 = sp + 16#64) (to_ : g 8 = dst) :
    CheckedArrives p t (fun u => Call routine .finalize sp g t.mem (sp + 16#64) 138#64 u ∧
      u.regs 11 = dst) := by
  rv_tap_open h env t here coreRV64ComputeEntrySchnorr as r mem top kept change code ex
  have r8 : r 8 = dst := (kept 8 (by decide)).trans to_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, ctx, by rv_saved kept⟩, r8⟩

/-- With the guard intact the function continues at the epilogue. -/
private theorem check (h : Point routine sp m rs g 138#64 t) (env : Env routine p sp t.mem)
    (own : readLE t.mem (sp + 120#64) 8 = guard) (global : g 18 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 150#64 u ∧ u.mem = t.mem) := by
  rv_tap_open h env t here coreRV64ComputeEntrySchnorr as r mem top kept change code ex
  replace own : readLE mem (sp + 120) 8 = guard := own
  have r18 : r 18 = cell := (kept 18 (by decide)).trans global
  rv_window code ex
  simp only [top, r18, own, same]
  refine ⟨env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The epilogue returns to the caller. -/
private theorem leave (h : Point routine sp m rs g 150#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 160#64 ∧
      ∀ j ∈ saved, u.regs j = r j) := by
  rv_tap_open h env t here coreRV64ComputeEntrySchnorr as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p here coreRV64ComputeEntrySchnorr.size) :=
    Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 4 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ table.map Prod.snd) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- From the guard check the function returns to the caller. -/
theorem finish (h : Point routine sp m rs g 138#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (global : g 18 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 160#64 ∧
      ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨u, path, pt, mem⟩ := check h env held.guard global live same
  obtain ⟨before, v, more, -, last, pc, vmem, top, regs⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even rest
  exact ⟨v, path.trans (more.tail last), pc, vmem.trans mem, top, regs⟩

end BtcLean.Impl.ISA.RV64.CacheSchnorr
