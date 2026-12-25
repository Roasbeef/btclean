import BtcLean.Impl.ISA.X86.EvalLegacyCount
import BtcLean.Impl.ISA.X86.RepStosq
import BtcLean.Impl.ISA.X86.SchnorrHashSigned
import BtcLean.Impl.ISA.X86.WitnessHashFinish

/-!
  # The hash of one output in x86-64 SignatureHashSchnorr

  For SINGLE the routine compares the index with the output count. It then
  writes the hash of that output, which it computes at most once and keeps
  in the execution data.

  Checked claims:
  * An index without an output leads to the return of false.
  * The second context lies at offset 256 of the frame and the digest at
    offset 80.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Bip143 (fetch put32)
open Core.Bip341 (scope)
open Eval.LegacyHash (outputCount)
open Eval.WitnessHash (below saved saved_all cleared codeAway)
open Hasher
open StackBlock (spots)
open CoreSha (library)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs tx exec row : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {i n : Nat} {kind : UInt8}

/-- The output type tells whether the hash of one output follows. -/
theorem singleSite (h : Point routine sp fs m rs g 658#64 t) (env : Env routine p sp t.mem)
    (slot : readLE t.mem (sp + 27#64) 1 = scope kind) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g
      (if scope kind == 3 then 1216#64 else 669#64) u ∧ u.mem = t.mem) := by
  x86_open h env t as r f mem top kept df change code ex
  replace slot : readLE mem (sp + 27) 1 = scope kind := slot
  x86_block code
  simp only [top, zeroAdd, slot]
  refine ⟨env.load 27#64 1 (by decide), ?_⟩
  rw [(scope_shift kind).2]
  cases scope kind == 3 <;>
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
      rfl⟩

/-- An index without an output leads to the return of false. Otherwise
the flag of the cache selects the next block. -/
theorem cacheSite {cached : Bool} (h : Point routine sp fs m rs g 1216#64 t)
    (env : Env routine p sp t.mem)
    (header : g 3 = tx) (index : g 13 = word i) (data : g 12 = exec) (valid : i < 2 ^ 15)
    (first : UserSpan p.readable (tx + 24#64) 8) (last : UserSpan p.readable (tx + 32#64) 8)
    (gap : (readLE t.mem (tx + 32#64) 8).toNat = (readLE t.mem (tx + 24#64) 8).toNat + 40 * n)
    (small : n ≤ 2 ^ 17) (flag : UserSpan p.readable (exec + 120#64) 1)
    (full : i < n → readLE t.mem (exec + 120#64) 1 = flagged cached) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧ Point routine sp fs m rs g
      (if i < n then if cached then 1259#64 else 1368#64 else 172#64) u) := by
  x86_open h env t as r f mem top kept df change code ex
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  have r12 : r 12 = exec := (kept 12 (by decide)).trans data
  have r13 : r 13 = word i := (kept 13 (by decide)).trans index
  replace gap : (readLE mem (tx + 32) 8).toNat = (readLE mem (tx + 24) 8).toNat + 40 * n := gap
  replace full : i < n → readLE mem (exec + 120) 1 = flagged cached := full
  have less : (word i).toNat < (word n).toNat ↔ i < n := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  x86_block code
  simp only [r3, r13, zeroAdd]
  refine ⟨last, first, ?_⟩
  have count := outputCount gap small
  change BitVec.sshiftRight (readLE mem (tx + 32) 8 - readLE mem (tx + 24) 8) 3 *
    -3689348814741910323 = word n at count
  rw [count]
  by_cases lt : i < n
  · rw [decide_eq_true (less.mpr lt), ite_eq_left lt]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
    x86_block code
    simp only [r12, zeroAdd, full lt]
    refine ⟨flag, ?_⟩
    cases cached <;>
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, by x86_kept kept with [], rfl, df,
        change⟩
  · rw [decide_eq_false (mt less.mp lt), ite_eq_right lt]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, by x86_kept kept with [], rfl, df,
      change⟩

/-- The cached hash is passed to Write. -/
theorem cachedSite (h : Point routine sp fs m rs g 1259#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (data : g 12 = exec) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + ctxAt) 1279#64 u ∧
      u.regs 6 = exec + 88#64 ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r12 : r 12 = exec := (kept 12 (by decide)).trans data
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx, r12]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_call env top kept

/-- The code goes on with the tapscript fields. -/
theorem singleJump (h : Point routine sp fs m rs g 1279#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 669#64 u ∧ u.mem = t.mem) := by
  x86_open h env t as r f mem top kept df change code ex
  x86_block code
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl⟩

/-- The second context is cleared and passed to its constructor. -/
theorem secondSite (h : Point routine sp fs m rs g 1368#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Call routine .construct sp fs (put g 14 (sp + 256#64))
      (repeatWord t.mem (sp + 256#64) 13 0) (sp + 256#64) 1402#64 u ∧ True) := by
  x86_open h env t as r f mem top kept df change code ex
  have room := env.store 256#64 104 (by decide)
  x86_block code
  have c13 : BitVec.zeroExtend 64 (BitVec.truncate 32 (13 : Word)) = 13 := by decide
  have c0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : Word)) = 0 := by decide
  simp only [top, zeroAdd, c13, c0]
  rw [ite_eq_left]
  rotate_left
  · exact ⟨df, room.1⟩
  refine ⟨room, ?_⟩
  dsimp only
  have next : Mapped here coreAMD64SignatureHashSchnorr (repeatWord mem (sp + 256#64) 13 0) := by
    have apart := codeAway room ex
    intro i hi
    exact (repeatWord_outside (apart _ hi)).trans (code _ hi)
  x86_block next
  simp only [top]
  refine ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  x86_kept kept with []
  exact ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩

/-- The output is passed to the output serializer. -/
theorem rowSite (h : Point routine sp fs m rs g 1402#64 t) (env : Env routine p sp t.mem)
    (ctx : g 14 = sp + 256#64) (header : g 3 = tx) (index : g 13 = word i)
    (rows : readLE t.mem (tx + 24#64) 8 + word (40 * i) = row)
    (read : UserSpan p.readable (tx + 24#64) 8) (first : UserSpan p.readable row 8) :
    CheckedArrives p t (fun u => Call routine .output sp fs g t.mem (sp + 256#64) 1430#64 u ∧
      u.regs 6 = readLE t.mem row 8 ∧ u.regs 2 = row + 8#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = sp + 256#64 := (kept 14 (by decide)).trans ctx
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  have r13 : r 13 = word i := (kept 13 (by decide)).trans index
  replace rows : readLE mem (tx + 24) 8 + word (40 * i) = row := rows
  have next : readLE mem (tx + 24) 8 + (word (40 * i) + 8) = row + 8#64 := by
    rw [← BitVec.add_assoc, rows]
    rfl
  x86_block code
  simp only [top, zeroAdd, addZero, r14, r3, r13, output_scale, next, rows]
  exact ⟨read, first, env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, rfl, by x86_kept kept with []⟩, rfl, rfl⟩

/-- The digest buffer is cleared and passed to Finalize. -/
theorem digestSite (h : Point routine sp fs m rs g 1430#64 t) (env : Env routine p sp t.mem)
    (ctx : g 14 = sp + 256#64) :
    CheckedArrives p t (fun u => Call routine .finalize sp fs g (cleared t.mem (sp + 80#64))
      (sp + 256#64) 1457#64 u ∧ u.regs 6 = sp + 80#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = sp + 256#64 := (kept 14 (by decide)).trans ctx
  x86_block code
  x86_store env code here coreAMD64SignatureHashSchnorr with [top, r14]
  rw [top]
  refine ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, ?_, rfl, rfl, by x86_kept kept with []⟩, rfl⟩
  simp only [cleared, BitVec.add_assoc]
  rfl

/-- The memory after the digest at `src` is copied to the output cache and
its flag is set. -/
def installed (m : Memory) (exec src : Word) : Memory :=
  put32 (storeLE 1 m (exec + 120#64) 1) (exec + 88#64) (readLE m src 8) (readLE m (src + 8#64) 8)
    (readLE m (src + 16#64) 8) (readLE m (src + 24#64) 8)

/-- The digest is copied to the empty cache and its flag is set. -/
theorem fillSite (h : Point routine sp fs m rs g 1457#64 t) (env : Env routine p sp t.mem)
    (data : g 12 = exec) (flag : UserSpan p.readable (exec + 120#64) 1)
    (empty : readLE t.mem (exec + 120#64) 1 = 0) (own : UserSpan p.writable (exec + 88#64) 33) :
    CheckedArrives p t (fun u => u.pc = here + 1259#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      u.directionFlag = false ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.mem = installed t.mem exec (sp + 80#64)) := by
  x86_open h env t as r f mem top kept df change code ex
  have r12 : r 12 = exec := (kept 12 (by decide)).trans data
  replace empty : readLE mem (exec + 120) 1 = 0 := empty
  x86_block code
  simp only [r12, zeroAdd, empty]
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨here + 1494#64, _, _, _, _⟩ _
  have a1 : BitVec.toNat (sp + 80) % 16 = 0 := env.vector 80#64 (by decide)
  have a2 : BitVec.toNat (sp + 96) % 16 = 0 := env.vector 96#64 (by decide)
  have safe := codeAway own ex
  x86_block code
  simp only [top, zeroAdd, BitVec.reduceAdd, a1, ↓reduceIte, true_and]
  refine ⟨env.load 80#64 16 (by decide), ?_⟩
  simp (disch := decide) only [put_apply, ite_eq_right, top, r12, a2, ↓reduceIte, true_and,
    BitVec.add_assoc, BitVec.reduceAdd]
  have away {c v : Word} {n : Nat} {heap : Memory} (o : Nat) (fits : o + n ≤ 33)
      (eq : c = 88#64 + BitVec.ofNat 64 o) (code : Mapped here coreAMD64SignatureHashSchnorr heap) :
      Mapped here coreAMD64SignatureHashSchnorr (storeLE n heap (exec + c) v) := by
    subst eq
    rw [← BitVec.add_assoc]
    exact code.afterStore n v (codeAway (own.field o n fits) ex)
  have write (o n : Nat) (fits : o + n ≤ 33) :
      UserSpan p.writable (exec + (88#64 + BitVec.ofNat 64 o)) n := by
    rw [← BitVec.add_assoc]
    exact own.field o n fits
  refine ⟨env.load 96#64 16 (by decide), write 32 1 (by decide), ?_⟩
  replace code := away (v := 1) (n := 1) (c := 120#64) 32 (by decide) (by decide) code
  x86_block code
  simp only [r12, zeroAdd, BitVec.reduceAdd]
  refine ⟨write 0 16 (by decide), ?_⟩
  replace code := away (v := readLE mem (sp + 88#64) 8) (n := 8) (c := 96#64) 8 (by decide)
    (by decide) (away (v := readLE mem (sp + 80#64) 8) (n := 8) (c := 88#64) 0 (by decide)
      (by decide) code)
  x86_block code
  simp only [r12, zeroAdd, BitVec.reduceAdd]
  refine ⟨write 16 16 (by decide), ?_⟩
  replace code := away (v := readLE mem (sp + 104#64) 8) (n := 8) (c := 112#64) 24 (by decide)
    (by decide) (away (v := readLE mem (sp + 96#64) 8) (n := 8) (c := 104#64) 16 (by decide)
      (by decide) code)
  x86_block code
  refine ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, df, by x86_kept kept with [], ?_⟩
  simp only [installed, put32, BitVec.add_assoc, BitVec.reduceAdd]

end BtcLean.Impl.ISA.X86.SchnorrHash
