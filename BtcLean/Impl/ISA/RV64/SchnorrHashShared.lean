import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.RV64.SchnorrHashOpening
import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The hashes over the whole transaction in RV64 SignatureHashSchnorr

  Without ANYONECANPAY the routine writes four cached hashes. For DEFAULT
  and ALL it also writes the hash over all outputs. The spend type
  follows from the signature version and the annex byte.


  Checked claims:
  * The routine writes exactly the cached hashes that the hash type
    selects.
  * The second local slot holds the annex byte.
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
open StackBlock (spots spots_mono)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cache exec w : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {leaf present : Bool}

/-- The hash over the outpoints is passed to Write. -/
theorem prevoutsSite (h : Point routine sp m rs g 572#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 584#64 u ∧
      u.regs 11 = cache ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r18 : r 18 = cache := (kept 18 (by decide)).trans hashes
  rv_window code ex
  simp only [r18]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The hash over the spent amounts is passed to Write. -/
theorem amountsSite (h : Point routine sp m rs g 584#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 598#64 u ∧
      u.regs 11 = cache + 96#64 ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r18 : r 18 = cache := (kept 18 (by decide)).trans hashes
  rv_window code ex
  simp only [r18]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The hash over the spent scripts is passed to Write. -/
theorem scriptsSite (h : Point routine sp m rs g 598#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 612#64 u ∧
      u.regs 11 = cache + 128#64 ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r18 : r 18 = cache := (kept 18 (by decide)).trans hashes
  rv_window code ex
  simp only [r18]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The hash over the sequence numbers is passed to Write. -/
theorem sequencesSite (h : Point routine sp m rs g 612#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 626#64 u ∧
      u.regs 11 = cache + 32#64 ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r18 : r 18 = cache := (kept 18 (by decide)).trans hashes
  rv_window code ex
  simp only [r18]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The hash over the outputs is passed to Write. -/
theorem outputsSite (h : Point routine sp m rs g 814#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 828#64 u ∧
      u.regs 11 = cache + 64#64 ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r18 : r 18 = cache := (kept 18 (by decide)).trans hashes
  rv_window code ex
  simp only [r18]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The first slot tells whether the hash over the outputs follows. -/
theorem scopeSite (h : Point routine sp m rs g 338#64 t) (env : Env routine p sp t.mem)
    (slot : readLE t.mem (sp + 0#64) 8 = w) :
    CheckedArrives p t (fun u => Point routine sp m rs g
      (if w == 1 then 814#64 else 346#64) u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  replace slot : readLE mem sp 8 = w := by rwa [BitVec.add_zero] at slot
  rv_window code ex
  simp only [top, slot]
  refine ⟨env.first (by decide), ?_⟩
  cases w == 1 <;> exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The four hashes are followed by the test of the output type. -/
theorem everyJump (h : Point routine sp m rs g 626#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 338#64 u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The hash over the outputs is followed by the spend type. -/
theorem outputsJump (h : Point routine sp m rs g 828#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 346#64 u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The spend type in its register. -/
def spend (leaf present : Bool) : Word :=
  (if leaf then 2 else 0) + if present then 1 else 0

/-- The code computes the spend type from the two flags. -/
theorem spend_eq (leaf present : Bool) :
    BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 (BitVec.truncate 32 (if leaf then (1 : Word) else 0) <<< 1) +
        if present then 1 else 0)) = spend leaf present := by
  cases leaf <;> cases present <;> decide

/-- The annex byte goes to the second slot and into the spend type. S11
receives the return value of the routine. -/
theorem annexSite (h : Point routine sp m rs g 346#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (data : g 19 = exec) (flag : g 25 = if leaf then 1 else 0)
    (one : DataAccess p.readable (exec + 40#64) 1) (checked : readLE t.mem (exec + 40#64) 1 = 1)
    (two : DataAccess p.readable (exec + 41#64) 1)
    (annexed : readLE t.mem (exec + 41#64) 1 = if present then 1 else 0) :
    CheckedArrives p t (fun u => u.pc = here + 376#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = put (put g 27 1) 25 (spend leaf present) j) ∧
      u.mem = storeLE 8 t.mem (sp + 8#64) (if present then 1 else 0) ∧
      u.regs 10 = sp + ctxAt ∧ u.regs 11 = sp + 30#64 ∧ u.regs 12 = 1#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r19 : r 19 = exec := (kept 19 (by decide)).trans data
  have r25 : r 25 = if leaf then 1 else 0 := (kept 25 (by decide)).trans flag
  replace checked : readLE mem (exec + 40) 1 = 1 := checked
  replace annexed : readLE mem (exec + 41) 1 = if present then 1 else 0 := annexed
  rv_window code ex
  simp only [r19, checked]
  refine ⟨one, ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  rv_window code ex
  simp only [r19, r25, annexed, top, spend_eq]
  refine ⟨two, Env.put env code (by decide) fun _ => ?_⟩
  exact ⟨_, .refl, rfl, top, by rv_writes kept with [put_apply], rfl, r24, rfl, rfl⟩

/-- The spend type is passed to Write. -/
theorem spendSite (h : Point routine sp m rs g 376#64 t) (env : Env routine p sp t.mem)
    (type : g 25 = w) (a0 : t.regs 10 = sp + ctxAt) (a1 : t.regs 11 = sp + 30#64)
    (a2 : t.regs 12 = 1#64) :
    CheckedArrives p t (fun u => Call routine .write sp g (storeLE 1 t.mem (sp + 30#64) w)
      (sp + ctxAt) 384#64 u ∧ u.regs 11 = sp + 30#64 ∧ u.regs 12 = BitVec.ofNat 64 1) := by
  schnorr_open h env t as r mem top kept change code ex
  have r25 : r 25 = w := (kept 25 (by decide)).trans type
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top, r25]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, a0, by rv_saved kept⟩, a1, a2⟩

end BtcLean.Impl.ISA.RV64.SchnorrHash
