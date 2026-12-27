import BtcLean.Impl.ISA.Core.CacheKey
import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.CacheEcdsaFrame
import BtcLean.Impl.ISA.RV64.HasherCall
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The blocks of RV64 ComputeEntryECDSA

  Checked claims:
  * The salted context is copied and the signature hash is passed to Write.
  * The first byte of the key gives the length for the second Write.
  * The third Write receives the bytes of the signature.
  * The entry is passed to Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CacheEcdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open CoreTap (word_ skip)
open Core (Announces)
open Core.Sha (seeded contextWords)
open Eval.WitnessHash (aligned_add saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard dst place : Word} {m : Memory}
  {rs : List (Word × Nat)} {g r : Nat → Word} {t : State}

/-- The live registers from the copy to the epilogue. -/
def live (g : Nat → Word) (cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 13 else if j = 9 then g 14 else if j = 18 then g 11
    else if j = 19 then cell else g j

/-- The salted context is copied. The signature hash is passed to Write. -/
theorem copySite (h : Point routine sp m rs (early r cell) 34#64 t)
    (env : Env routine p sp t.mem) (source : Foreign routine p sp place 104)
    (even : place.toNat % 8 = 0)
    (args : t.regs 10 = sp ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 15 = place) :
    CheckedArrives p t (fun u =>
      Call routine .write sp (live r cell) (seeded t.mem sp 0#64 place) (sp + 0#64) 104#64 u ∧
        u.regs 11 = r 12 ∧ u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeEntryECDSA as q mem top kept change code ex
  replace args : q 10 = sp ∧ q 11 = r 11 ∧ q 12 = r 12 ∧ q 13 = r 13 ∧ q 15 = place := args
  obtain ⟨a0, a1, a2, a3, a5⟩ := args
  have at_ (o : Nat) (fit : o + 8 ≤ 104) (mod : (BitVec.ofNat 64 o).toNat % 8 = 0) :
      DataAccess p.readable (place + BitVec.ofNat 64 o) 8 ∧
        Foreign routine p sp (place + BitVec.ofNat 64 o) 8 :=
    have := source.field o 8 fit
    ⟨this.load even ⟨mod, rfl⟩, this⟩
  have w0 : Foreign routine p sp place 8 := source.head 8 (by decide)
  have w1 := at_ 8 (by decide) (by decide)
  have w2 := at_ 16 (by decide) (by decide)
  have w3 := at_ 24 (by decide) (by decide)
  have w4 := at_ 32 (by decide) (by decide)
  have w5 := at_ 40 (by decide) (by decide)
  have w6 := at_ 48 (by decide) (by decide)
  have w7 := at_ 56 (by decide) (by decide)
  have w8 := at_ 64 (by decide) (by decide)
  have w9 := at_ 72 (by decide) (by decide)
  have w10 := at_ 80 (by decide) (by decide)
  have w11 := at_ 88 (by decide) (by decide)
  have w12 := at_ 96 (by decide) (by decide)
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  have more (a b : Word) (ne : a ≠ b) : (place + a != place + b) = true := by
    simpa using ne
  rv_window code ex
  simp only [a0, a5]
  refine ⟨⟨even, w0.1⟩, w1.1, w2.1, w3.1, Env.putFirst env code (by decide) ?_⟩
  clear code
  intro code
  replace code : Mapped here coreRV64ComputeEntryECDSA _ := code
  rv_window code ex
  rv_store env code ex here coreRV64ComputeEntryECDSA with
    [a0, a5, BitVec.add_assoc, BitVec.reduceAdd]
  have first {a : Word} (far : Foreign routine p sp a 8) (heap : Memory) (v : Word) :
      readLE (storeLE 8 heap sp v) a 8 = readLE heap a 8 := by
    have := skip far (heap := heap) (o := 0#64) (v := v) (n := 8) (by decide)
    rwa [shape] at this
  simp only [a5, more 32 96 (by decide), ↓reduceIte, BitVec.reduceNeg, BitVec.reduceAdd]
  rv_window code ex
  refine ⟨w4.1, w5.1, w6.1, w7.1, ?_⟩
  simp only [BitVec.ofNat_eq_ofNat]
  simp (disch := decide) only [skip w4.2, skip w5.2, skip w6.2, skip w7.2, first w4.2, first w5.2,
    first w6.2, first w7.2]
  rv_store env code ex here coreRV64ComputeEntryECDSA with
    [a0, a5, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [more 64#64 96#64 (by decide), ↓reduceIte, BitVec.reduceNeg, BitVec.reduceAdd]
  rv_window code ex
  refine ⟨w8.1, w9.1, w10.1, w11.1, ?_⟩
  simp only [BitVec.ofNat_eq_ofNat]
  simp (disch := decide) only [skip w8.2, skip w9.2, skip w10.2, skip w11.2, first w8.2,
    first w9.2, first w10.2, first w11.2]
  rv_store env code ex here coreRV64ComputeEntryECDSA with
    [a0, a5, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  refine ⟨w12.1, ?_⟩
  simp only [BitVec.ofNat_eq_ofNat]
  simp (disch := decide) only [skip w12.2, first w12.2]
  rv_store env code ex here coreRV64ComputeEntryECDSA with
    [a0, a5, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨_, .refl, ⟨rfl, ?_, top, rfl, a0.trans shape.symm, ?_⟩, a2, rfl⟩
  · simp only [seeded, contextWords, List.foldl_cons, List.foldl_nil, BitVec.zero_add,
      BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  · have old (j : Nat) (mem : j ∈ saved) (no : j ∉ [9, 19]) : q j = r j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      simpa [early, no] using kept j mem
    refine saved_all.mpr ?_
    exact ⟨old 3 (by decide) (by decide), old 4 (by decide) (by decide), a3,
      kept 9 (by decide), a1, kept 19 (by decide), old 20 (by decide) (by decide),
      old 21 (by decide) (by decide), old 22 (by decide) (by decide),
      old 23 (by decide) (by decide), old 24 (by decide) (by decide),
      old 25 (by decide) (by decide), old 26 (by decide) (by decide),
      old 27 (by decide) (by decide)⟩

/-- The length of the key follows from its first byte. The key is passed to
Write. -/
theorem keySite {key size : Word} {tag : UInt8} (h : Point routine sp m rs g 104#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 10 = sp + 0#64) (at_ : g 9 = key)
    (read : Span p.readable key 1) (first : readLE t.mem key 1 = tag.toBitVec.zeroExtend 64)
    (shape : Announces tag size) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + 0#64) 150#64 u ∧
      u.regs 11 = key ∧ u.regs 12 = size) := by
  rv_tap_open h env t here coreRV64ComputeEntryECDSA as r mem top kept change code ex
  replace ctx : r 10 = sp + 0#64 := ctx
  replace first : readLE mem key 1 = tag.toBitVec.zeroExtend 64 := first
  have r9 : r 9 = key := (kept 9 (by decide)).trans at_
  rv_window code ex
  simp only [r9, first]
  refine ⟨⟨Nat.mod_one _, read⟩, ?_⟩
  rcases shape with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩
  all_goals
    simp (config := { decide := true }) only [↓reduceIte]
    iterate 4 try rv_window code ex
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, ctx, by rv_saved kept⟩, r9, rfl⟩

/-- The signature is passed to Write. -/
theorem sigSite {vec data len : Word} (h : Point routine sp m rs g 150#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 10 = sp + 0#64) (at_ : g 8 = vec)
    (even : vec.toNat % 8 = 0) (read : Span p.readable vec 16)
    (first : readLE t.mem vec 8 = data) (last : readLE t.mem (vec + 8#64) 8 = data + len) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + 0#64) 164#64 u ∧
      u.regs 11 = data ∧ u.regs 12 = len) := by
  rv_tap_open h env t here coreRV64ComputeEntryECDSA as r mem top kept change code ex
  replace ctx : r 10 = sp + 0#64 := ctx
  replace first : readLE mem vec 8 = data := first
  replace last : readLE mem (vec + 8#64) 8 = data + len := last
  have r8 : r 8 = vec := (kept 8 (by decide)).trans at_
  have two : DataAccess p.readable (vec + 8#64) 8 :=
    ⟨aligned_add even (by decide) (by decide), read.field 8 8 (by decide)⟩
  have size : data + len - data = len := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rv_window code ex
  simp only [r8, BitVec.ofNat_eq_ofNat, first, last, size]
  exact ⟨⟨even, by simpa using read.field 0 8 (by decide)⟩, two, _, .refl,
    ⟨rfl, rfl, top, rfl, ctx, by rv_saved kept⟩, rfl, rfl⟩

/-- The entry is passed to Finalize. -/
theorem finalSite (h : Point routine sp m rs g 164#64 t) (env : Env routine p sp t.mem)
    (ctx : t.regs 10 = sp + 0#64) (to_ : g 18 = dst) :
    CheckedArrives p t (fun u => Call routine .finalize sp g t.mem (sp + 0#64) 174#64 u ∧
      u.regs 11 = dst) := by
  rv_tap_open h env t here coreRV64ComputeEntryECDSA as r mem top kept change code ex
  have r18 : r 18 = dst := (kept 18 (by decide)).trans to_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, ctx, by rv_saved kept⟩, r18⟩

/-- With the guard intact the function continues at the epilogue. -/
private theorem check (h : Point routine sp m rs g 174#64 t) (env : Env routine p sp t.mem)
    (own : readLE t.mem (sp + 104#64) 8 = guard) (global : g 19 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 186#64 u ∧ u.mem = t.mem) := by
  rv_tap_open h env t here coreRV64ComputeEntryECDSA as r mem top kept change code ex
  replace own : readLE mem (sp + 104) 8 = guard := own
  have r19 : r 19 = cell := (kept 19 (by decide)).trans global
  rv_window code ex
  simp only [top, r19, own, same]
  refine ⟨env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The epilogue returns to the caller. -/
private theorem leave (h : Point routine sp m rs g 186#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 160#64 ∧
      ∀ j ∈ saved, u.regs j = r j) := by
  rv_tap_open h env t here coreRV64ComputeEntryECDSA as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p here coreRV64ComputeEntryECDSA.size) :=
    Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 5 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ table.map Prod.snd) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- From the guard check the function returns to the caller. -/
theorem finish (h : Point routine sp m rs g 174#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (global : g 19 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 160#64 ∧
      ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨u, path, pt, mem⟩ := check h env held.guard global live same
  obtain ⟨before, v, more, -, last, pc, vmem, top, regs⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even rest
  exact ⟨v, path.trans (more.tail last), pc, vmem.trans mem, top, regs⟩

end BtcLean.Impl.ISA.RV64.CacheEcdsa
