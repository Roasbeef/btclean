import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.RV64.SchnorrHashOpening
import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The annex in RV64 SignatureHashSchnorr

  The second local slot tells whether the input has an annex. If so the
  routine writes its hash from the execution data.


  Checked claims:
  * The context receives the hash of the annex if there is one.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Eval.WitnessHash (below saved_all signed signed_eq)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots clearSpot)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp exec w : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {i k : Nat} {post : State → Prop}
  {bytes : List UInt8} {body : TxBody} {annex : Option (List UInt8)}
  {ext : Option Script.Sighash.ScriptPathExtension}

/-- The second slot selects the next block. -/
theorem presentSite (h : Point routine sp m rs g 400#64 t) (env : Env routine p sp t.mem)
    (slot : readLE t.mem (sp + 8#64) 8 = w) :
    CheckedArrives p t (fun u => Point routine sp m rs g
      (if w != 0 then 762#64 else 406#64) u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  replace slot : readLE mem (sp + 8) 8 = w := slot
  rv_window code ex
  simp only [top, slot]
  refine ⟨env.get (by decide), ?_⟩
  cases w != 0 <;> exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The hash of the annex is passed to Write. -/
theorem annexHashSite (h : Point routine sp m rs g 762#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (data : g 19 = exec) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 776#64 u ∧
      u.regs 11 = exec + 42#64 ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r19 : r 19 = exec := (kept 19 (by decide)).trans data
  rv_window code ex
  simp only [r19]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The code goes on with SINGLE. -/
theorem annexJump (h : Point routine sp m rs g 776#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 406#64 u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The hash of the annex is appended if there is one. -/
theorem annexed (env : Env routine p sp m)
    (given : ExecData p.readable routine.zone sp m exec i body annex ext)
    (slot : readLE m (sp + 8#64) 8 = if annex.isSome then 1 else 0)
    (h : At sp m g bytes k 400#64 t) (ctx : g 24 = sp + ctxAt) (data : g 19 = exec)
    (room : k + 100 < 2 ^ 64)
    (next : ∀ u, At sp m g (bytes ++ annexHash annex) (k + 32) 406#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  refine Served.block (presentSite h.toPoint (h.live env)
    ((h.mem.read (clearSpot sp 8#64 8 (by decide))).trans slot)) fun t1 h1 => ?_
  cases annex with
  | none =>
    have at_ : At sp m g bytes k 406#64 t1 := ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size⟩
    refine next t1 ?_
    rw [annexHash, List.append_nil]
    exact at_.weaken (by omega)
  | some a =>
    have at_ : At sp m g bytes k 762#64 t1 := ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size⟩
    refine at_.direct env (annexHashSite at_.toPoint (at_.live env) ctx data)
      (given.area.field 42 32 (by decide)) (given.annexed a rfl) (fun t2 h2 => ?_) (by omega)
    refine Served.block (annexJump h2.toPoint (h2.live env)) fun t3 h3 => ?_
    exact next t3 ⟨⟨h3.1, h3.2 ▸ h2.data⟩, h2.size⟩

end BtcLean.Impl.ISA.RV64.SchnorrHash
