import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.X86.SchnorrHashModes
import BtcLean.Impl.ISA.X86.SchnorrHashOpening

/-!
  # The hashes over the whole transaction in x86-64 SignatureHashSchnorr

  Without ANYONECANPAY the routine writes four cached hashes. For DEFAULT
  and ALL it also writes the hash over all outputs. The spend type
  follows from the signature version and the annex byte.

  Checked claims:
  * The routine writes exactly the cached hashes that the hash type
    selects.
  * The slot of the version flag then holds the annex byte.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Bip341 (scope)
open Eval.WitnessHash (below saved saved_all)
open Hasher
open StackBlock (spots spots_mono)
open CoreSha (library)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs cache exec w : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {leaf present : Bool} {kind : UInt8}

/-- The hash over the outpoints is passed to Write. R15 keeps the address
of the context for the next three calls. -/
theorem prevoutsSite (h : Point routine sp fs m rs (put g 15 w) 955#64 t)
    (env : Env routine p sp t.mem) (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt)
    (hashes : g 14 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp fs (put g 15 (sp + ctxAt))
      (spilled t.mem sp (t.regs 1) (t.regs 11)) (sp + ctxAt) 985#64 u ∧
        u.regs 6 = cache ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = cache := (kept 14 (by decide)).trans hashes
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx, r14]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The hash over the spent amounts is passed to Write. -/
theorem amountsSite (h : Point routine sp fs m rs g 985#64 t) (env : Env routine p sp t.mem)
    (ctx : g 15 = sp + ctxAt) (hashes : g 14 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + ctxAt) 1002#64 u ∧
      u.regs 6 = cache + 96#64 ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = cache := (kept 14 (by decide)).trans hashes
  have r15 : r 15 = sp + ctxAt := (kept 15 (by decide)).trans ctx
  x86_block code
  simp only [zeroAdd, r14, r15]
  x86_call env top kept

/-- The hash over the spent scripts is passed to Write. -/
theorem scriptsSite (h : Point routine sp fs m rs g 1002#64 t) (env : Env routine p sp t.mem)
    (ctx : g 15 = sp + ctxAt) (hashes : g 14 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + ctxAt) 1022#64 u ∧
      u.regs 6 = cache + 128#64 ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = cache := (kept 14 (by decide)).trans hashes
  have r15 : r 15 = sp + ctxAt := (kept 15 (by decide)).trans ctx
  x86_block code
  simp only [zeroAdd, r14, r15]
  x86_call env top kept

/-- The hash over the sequence numbers is passed to Write. -/
theorem sequencesSite (h : Point routine sp fs m rs g 1022#64 t) (env : Env routine p sp t.mem)
    (ctx : g 15 = sp + ctxAt) (hashes : g 14 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + ctxAt) 1039#64 u ∧
      u.regs 6 = cache + 32#64 ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = cache := (kept 14 (by decide)).trans hashes
  have r15 : r 15 = sp + ctxAt := (kept 15 (by decide)).trans ctx
  x86_block code
  simp only [zeroAdd, r14, r15]
  x86_call env top kept

/-- The four hashes are followed by the test of the output type. The index
and the version flag return to registers. -/
theorem everyJump (h : Point routine sp fs m rs g 1039#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 539#64 u ∧ u.mem = t.mem ∧
      u.regs 11 = readLE t.mem (sp + 28#64) 1 ∧
      u.regs 1 = resize false (readLE t.mem (sp + 32#64) 4)) := by
  x86_open h env t as r f mem top kept df change code ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨env.load 32#64 4 (by decide), env.load 28#64 1 (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl, rfl, rfl⟩

/-- The output type tells whether the hash over the outputs follows. -/
theorem scopeTest (h : Point routine sp fs m rs g 539#64 t) (env : Env routine p sp t.mem)
    (slot : readLE t.mem (sp + 27#64) 1 = scope kind) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g
      (if scope kind == 1 then 1320#64 else 550#64) u ∧ u.mem = t.mem ∧ u.regs 11 = t.regs 11 ∧
        u.regs 1 = t.regs 1) := by
  x86_open h env t as r f mem top kept df change code ex
  replace slot : readLE mem (sp + 27) 1 = scope kind := slot
  x86_block code
  simp only [top, zeroAdd, slot]
  refine ⟨env.load 27#64 1 (by decide), ?_⟩
  rw [(scope_shift kind).1]
  cases scope kind == 1 <;>
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
      rfl, rfl, rfl⟩

/-- The hash over the outputs is passed to Write. -/
theorem outputsSite (h : Point routine sp fs m rs g 1320#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (hashes : g 14 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (spilled t.mem sp (t.regs 1) (t.regs 11)) (sp + ctxAt) 1348#64 u ∧
        u.regs 6 = cache + 64#64 ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = cache := (kept 14 (by decide)).trans hashes
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx, r14]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The hash over the outputs is followed by the spend type. -/
theorem outputsJump (h : Point routine sp fs m rs g 1348#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 550#64 u ∧ u.mem = t.mem ∧
      u.regs 11 = readLE t.mem (sp + 28#64) 1 ∧
      u.regs 1 = resize false (readLE t.mem (sp + 32#64) 4)) := by
  x86_open h env t as r f mem top kept df change code ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨env.load 32#64 4 (by decide), env.load 28#64 1 (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl, rfl, rfl⟩

/-- The spend type in its register. -/
def spend (leaf present : Bool) : Word :=
  (if leaf then 2 else 0) + if present then 1 else 0

/-- The code computes the spend type from the two flags. -/
theorem spend_eq (leaf present : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 ((if present = true then (1 : Word) else 0) +
      (if leaf = true then (1 : Word) else 0) <<< 1)) = spend leaf present := by
  cases leaf <;> cases present <;> decide

/-- The annex byte goes to a slot and into the spend type, which is passed
to Write. R15 receives the return value of the routine. -/
theorem spendSite (h : Point routine sp fs m rs (put g 15 w) 550#64 t)
    (env : Env routine p sp t.mem) (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt)
    (data : g 12 = exec) (flag : t.regs 11 = if leaf then 1 else 0)
    (one : UserSpan p.readable (exec + 40#64) 1) (checked : readLE t.mem (exec + 40#64) 1 = 1)
    (two : UserSpan p.readable (exec + 41#64) 1)
    (annexed : readLE t.mem (exec + 41#64) 1 = if present then 1 else 0) :
    CheckedArrives p t (fun u => Call routine .write sp fs (put g 15 1)
      (storeLE 1 (spilled t.mem sp (t.regs 1) (if present then 1 else 0)) (sp + 54#64)
        (spend leaf present)) (sp + ctxAt) 608#64 u ∧
        u.regs 6 = sp + 54#64 ∧ u.regs 2 = BitVec.ofNat 64 1) := by
  x86_open h env t as r f mem top kept df change code ex
  have r12 : r 12 = exec := (kept 12 (by decide)).trans data
  replace checked : readLE mem (exec + 40) 1 = 1 := checked
  replace annexed : readLE mem (exec + 41) 1 = if present then 1 else 0 := annexed
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  replace flag : r 11 = if leaf then 1 else 0 := flag
  x86_block code
  simp only [zeroAdd, r12, checked]
  refine ⟨one, ?_⟩
  change CheckedArrives p ⟨here + 565#64, _, _, _, _⟩ _
  x86_block code
  simp only [top, r12, annexed, zeroAdd, ctx]
  refine ⟨two, env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top, flag]
  rw [spend_eq]
  x86_call env top kept

end BtcLean.Impl.ISA.X86.SchnorrHash
