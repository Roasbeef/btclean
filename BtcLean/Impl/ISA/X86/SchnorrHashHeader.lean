import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.X86.SchnorrHashModes
import BtcLean.Impl.ISA.X86.SchnorrHashOpening

/-!
  # The header in x86-64 SignatureHashSchnorr

  The routine tests the hash type, keeps the output type in a local slot
  and writes the hash type, the version and the lock time.

  Checked claims:
  * A hash type that BIP341 does not define leads to the return of false.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Eval.WitnessHash (below saved saved_all)
open Hasher
open StackBlock (spots spots_mono)
open CoreSha (library)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs tx : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {kind : UInt8}

/-- DEFAULT has its own copy of the header. The index and the version flag
return to registers. -/
theorem kindSite (h : Point routine sp fs m rs g 380#64 t) (env : Env routine p sp t.mem)
    (type : (g 15).truncate 8 = kind.toBitVec) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g
        (if kind == 0 then 848#64 else 399#64) u ∧ u.mem = t.mem ∧
      u.regs 11 = readLE t.mem (sp + 27#64) 1 ∧
      u.regs 1 = resize false (readLE t.mem (sp + 28#64) 4)) := by
  x86_open h env t as r f mem top kept df change code ex
  have r15 : r 15 = g 15 := kept 15 (by decide)
  x86_block code
  simp only [top, r15, type, zeroAdd, zero_test]
  refine ⟨env.load 27#64 1 (by decide), env.load 28#64 4 (by decide), ?_⟩
  cases kind == 0 <;>
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
      rfl, rfl, rfl⟩

/-- Every other hash type keeps its output type in a slot. -/
theorem scopeSite (h : Point routine sp fs m rs g 399#64 t) (env : Env routine p sp t.mem)
    (type : (g 15).truncate 8 = kind.toBitVec) (some : kind ≠ 0) :
    CheckedArrives p t (fun u => u.pc = here + (if isValidHashType kind then 427#64 else 172#64) ∧
      u.regs 4 = sp ∧ u.fsBase = fs ∧ u.directionFlag = false ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.regs 11 = t.regs 11 ∧ u.regs 1 = t.regs 1 ∧
      ∃ v : Word, (v.truncate 8).zeroExtend 64 = scope kind ∧
        u.mem = storeLE 1 t.mem (sp + 27#64) v) := by
  x86_open h env t as r f mem top kept df change code ex
  have r15 : r 15 = g 15 := kept 15 (by decide)
  have low := small_test type
  have slot : ((resize false (resize false (g 15) &&& 3)).truncate 8).zeroExtend 64 =
      scope kind := by
    refine scope_slot type some ((low_half _).trans ?_)
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_and]
    exact congrArg (· &&& _) (low_half _)
  x86_block code
  simp only [r15, zeroAdd]
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  rw [r15]
  rw [show BitVec.zeroExtend 64 (3 : BitVec 8) = (3 : Word) by decide, low]
  replace code : Mapped here coreAMD64SignatureHashSchnorr
    (storeLE 1 mem (sp + 27#64) (resize false (resize false (g 15) &&& 3))) := code
  change CheckedArrives p ⟨_, put (put r 0 _) 0 _, _,
    storeLE 1 mem (sp + 27#64) (resize false (resize false (g 15) &&& 3)), _⟩ _
  revert code
  generalize resize false (resize false (g 15) &&& 3) = v at slot ⊢
  intro code
  by_cases small : kind ≤ 3
  · rw [decide_eq_true small, small_valid kind small]
    exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, df, by x86_kept kept with [], rfl, rfl,
      v, slot, rfl⟩
  · rw [decide_eq_false small]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
    x86_block code
    rw [r15, show BitVec.zeroExtend 64 (2 : BitVec 8) = (2 : Word) by decide,
      high_test type small (v := BitVec.zeroExtend 64 (BitVec.truncate 32 _))
        ((low_half _).trans (by rw [zeroAdd, zeroAdd]))]
    cases isValidHashType kind <;>
      exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, df, by x86_kept kept with [], rfl,
        rfl, v, slot, rfl⟩

/-- The hash type is passed to Write. -/
theorem typeSite (h : Point routine sp fs m rs g 427#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 1 (spilled t.mem sp (t.regs 1) (t.regs 11)) (sp + 53#64) (g 15)) (sp + ctxAt)
        461#64 u ∧ u.regs 6 = sp + 53#64 ∧ u.regs 2 = BitVec.ofNat 64 1) := by
  x86_open h env t as r f mem top kept df change code ex
  have r15 : r 15 = g 15 := kept 15 (by decide)
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top, r15]
  x86_call env top kept

/-- For DEFAULT the hash type byte is zero. -/
theorem zeroTypeSite (h : Point routine sp fs m rs g 848#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .write sp fs (put g 15 (sp + ctxAt))
      (storeLE 1 (spilled t.mem sp (t.regs 1) (t.regs 11)) (sp + 53#64) 0) (sp + ctxAt)
        885#64 u ∧ u.regs 6 = sp + 53#64 ∧ u.regs 2 = BitVec.ofNat 64 1) := by
  x86_open h env t as r f mem top kept df change code ex
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The version is passed to Write. -/
theorem versionSite (h : Point routine sp fs m rs g 461#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt)
    (header : g 3 = tx) (read : UserSpan p.readable (tx + 48#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 60#64) (resize false (readLE t.mem (tx + 48#64) 4))) (sp + ctxAt)
        488#64 u ∧ u.regs 6 = sp + 60#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx, r3]
  refine ⟨read, env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The lock time is passed to Write. -/
theorem lockSite (h : Point routine sp fs m rs g 488#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt)
    (header : g 3 = tx) (read : UserSpan p.readable (tx + 52#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 56#64) (resize false (readLE t.mem (tx + 52#64) 4))) (sp + ctxAt)
        515#64 u ∧ u.regs 6 = sp + 56#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx, r3]
  refine ⟨read, env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- For DEFAULT the version is passed by a second copy of the code. -/
theorem zeroVersionSite (h : Point routine sp fs m rs g 885#64 t) (env : Env routine p sp t.mem)
    (ctx : g 15 = sp + ctxAt)
    (header : g 3 = tx) (read : UserSpan p.readable (tx + 48#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 60#64) (resize false (readLE t.mem (tx + 48#64) 4))) (sp + ctxAt)
        910#64 u ∧ u.regs 6 = sp + 60#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  have r15 : r 15 = sp + ctxAt := (kept 15 (by decide)).trans ctx
  x86_block code
  simp only [top, zeroAdd, r3]
  refine ⟨read, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top, r15]
  x86_call env top kept

/-- For DEFAULT the lock time is passed by a second copy of the code. -/
theorem zeroLockSite (h : Point routine sp fs m rs g 910#64 t) (env : Env routine p sp t.mem)
    (ctx : g 15 = sp + ctxAt)
    (header : g 3 = tx) (read : UserSpan p.readable (tx + 52#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 56#64) (resize false (readLE t.mem (tx + 52#64) 4))) (sp + ctxAt)
        935#64 u ∧ u.regs 6 = sp + 56#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  have r15 : r 15 = sp + ctxAt := (kept 15 (by decide)).trans ctx
  x86_block code
  simp only [top, zeroAdd, r3]
  refine ⟨read, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top, r15]
  x86_call env top kept

/-- DEFAULT commits to all outputs and has a zero hash type byte. The index
and the version flag return to registers. -/
theorem zeroAnySite (h : Point routine sp fs m rs g 935#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => u.pc = here + 955#64 ∧
      u.regs 4 = sp ∧ u.fsBase = fs ∧ u.directionFlag = false ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.mem = storeLE 1 (storeLE 1 t.mem (sp + 27#64) 1) (sp + 40#64) 0 ∧
      u.regs 11 = readLE t.mem (sp + 28#64) 1 ∧
      u.regs 1 = resize false (readLE t.mem (sp + 32#64) 4)) := by
  x86_open h env t as r f mem top kept df change code ex
  x86_block code
  simp only [top, zeroAdd]
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  simp only [zeroAdd, top, BitVec.reduceAdd]
  simp (disch := decide) only [DisjointRead.read_field]
  refine ⟨env.load 28#64 1 (by decide), ?_⟩
  refine Env.put env code (by decide) ?_
  clear code
  intro code
  replace code : Mapped here coreAMD64SignatureHashSchnorr _ := code
  x86_block code 955
  simp only [zeroAdd, top, BitVec.reduceAdd]
  simp (disch := decide) only [DisjointRead.read_field]
  refine ⟨env.load 32#64 4 (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, df, by x86_kept kept with [], rfl, rfl,
    rfl⟩

/-- The sign of the hash type byte selects the next block. The index and
the version flag return to registers. -/
theorem anySite (h : Point routine sp fs m rs g 515#64 t) (env : Env routine p sp t.mem)
    (type : (g 15).truncate 8 = kind.toBitVec) :
    CheckedArrives p t (fun u =>
      u.pc = here + (if anyoneCanPay kind then 539#64 else 955#64) ∧
      u.regs 4 = sp ∧ u.fsBase = fs ∧ u.directionFlag = false ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.mem = storeLE 1 t.mem (sp + 40#64) (g 15) ∧
      u.regs 11 = readLE t.mem (sp + 28#64) 1 ∧
      u.regs 1 = resize false (readLE t.mem (sp + 32#64) 4)) := by
  x86_open h env t as r f mem top kept df change code ex
  have r15 : r 15 = g 15 := kept 15 (by decide)
  x86_block code
  simp only [top, zeroAdd, r15, type]
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  simp only [zeroAdd, top, BitVec.reduceAdd]
  simp (disch := decide) only [DisjointRead.read_field]
  refine ⟨env.load 28#64 1 (by decide), env.load 32#64 4 (by decide), ?_⟩
  rw [sign_test]
  cases anyoneCanPay kind <;>
    exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, df, by x86_kept kept with [], rfl, rfl,
      rfl⟩

end BtcLean.Impl.ISA.X86.SchnorrHash
