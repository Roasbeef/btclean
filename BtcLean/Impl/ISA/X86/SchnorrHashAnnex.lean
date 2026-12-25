import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.X86.SchnorrHashSigned

/-!
  # The annex in x86-64 SignatureHashSchnorr

  A local slot tells whether the input has an annex. If so the routine
  writes its hash from the execution data.

  Checked claims:
  * The context receives the hash of the annex if there is one.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash.Taproot
open Core.Bip341
open Eval.WitnessHash (below saved saved_all)
open Hasher
open StackBlock (spots)
open CoreSha (library)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs exec : Word} {m l : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {i k : Nat} {post : State → Prop} {kind : UInt8}
  {bytes : List UInt8} {body : TxBody} {annex : Option (List UInt8)} {present : Bool}
  {ext : Option Script.Sighash.ScriptPathExtension}

/-- The slot of the annex byte selects the next block. -/
theorem presentSite (h : Point routine sp fs m rs g 647#64 t) (env : Env routine p sp t.mem)
    (slot : readLE t.mem (sp + 28#64) 1 = flagged present) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g
      (if present then 1288#64 else 658#64) u ∧ u.mem = t.mem) := by
  x86_open h env t as r f mem top kept df change code ex
  replace slot : readLE mem (sp + 28) 1 = flagged present := slot
  x86_block code
  simp only [top, slot, zeroAdd]
  refine ⟨env.load 28#64 1 (by decide), ?_⟩
  cases present <;>
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
      rfl⟩

/-- The hash of the annex is passed to Write. -/
theorem annexHashSite (h : Point routine sp fs m rs g 1288#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (data : g 12 = exec) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + ctxAt) 1308#64 u ∧
      u.regs 6 = exec + 42#64 ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r12 : r 12 = exec := (kept 12 (by decide)).trans data
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx, r12]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_call env top kept

/-- The code goes on with SINGLE. -/
theorem annexJump (h : Point routine sp fs m rs g 1308#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 658#64 u ∧ u.mem = t.mem) := by
  x86_open h env t as r f mem top kept df change code ex
  x86_block code
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl⟩

/-- The hash of the annex is appended if there is one. -/
theorem annexed (env : Env routine p sp m)
    (given : ExecData (user p) routine.zone sp m exec i body annex ext)
    (h : At sp fs m l g bytes k 647#64 t) (late : Late l sp kind annex.isSome)
    (data : g 12 = exec) (room : k + 100 < 2 ^ 64)
    (next : ∀ u, At sp fs m l g (bytes ++ annexHash annex) (k + 32) 658#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  refine Served.block (presentSite (h.toPoint.rebase []) (h.live env) (h.late late).2.2)
    fun t1 h1 => ?_
  have h1 := h.same h1.1
  cases annex with
  | none =>
    refine next t1 ?_
    rw [annexHash, List.append_nil]
    exact h1.weaken (by omega)
  | some a =>
    refine h1.direct env (annexHashSite h1.toPoint (h1.live env) (h1.late late).1 data)
      (given.area.field 42 32 (by decide)) (given.annexed a rfl) (fun t2 h2 => ?_) (by omega)
    refine Served.block (annexJump (h2.toPoint.rebase []) (h2.live env)) fun t3 h3 => ?_
    exact next t3 (h2.same h3.1)

end BtcLean.Impl.ISA.X86.SchnorrHash
