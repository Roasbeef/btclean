import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.RV64.SchnorrHashOpening
import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The header in RV64 SignatureHashSchnorr

  The routine tests the hash type, keeps the output type in a local slot
  and writes the hash type, the version and the lock time. DEFAULT takes
  its own copy of this code.

  Checked claims:
  * A hash type that BIP341 does not define leads to the return of false.
  * For every other hash type the context receives the four header
    fields, and the next block depends on ANYONECANPAY.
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

variable {p : Permissions} {sp tx row off : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {post : State → Prop} {kind : UInt8} {i k : Nat}
  {body : TxBody} {input : TxIn} {bytes : List UInt8}

/-- Every tested hash type keeps its output type in the first slot. -/
theorem kindSite (h : Point routine sp m rs g 252#64 t) (env : Env routine p sp t.mem)
    (type : g 21 = wide kind) (some : kind ≠ 0) :
    CheckedArrives p t (fun u =>
      u.pc = (if isValidHashType kind then here + 282#64 else here + 132#64) ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = g j) ∧ u.mem = storeLE 8 t.mem (sp + 0#64) (scope kind)) := by
  schnorr_open h env t as r mem top kept change code ex
  have r21 : r 21 = wide kind := (kept 21 (by decide)).trans type
  have zero : sp + 0#64 = sp := BitVec.add_zero sp
  have slot : scope kind = wide kind &&& 3 := ite_eq_right some
  rw [slot, zero]
  rv_window code ex
  simp only [r21, wide_zero, show (kind == 0) = false by simpa using some, Bool.false_eq_true,
    ↓reduceIte]
  rv_window code ex
  simp only [top, r21]
  refine Env.putFirst env code (by decide) ?_
  clear code
  intro code
  replace code : Mapped here coreRV64SignatureHashSchnorr _ := code
  have ok := accepted kind
  have bad := rejected kind
  unfold high at ok bad
  rv_window code ex
  simp only [r21]
  cases valid : isValidHashType kind with
  | true =>
    split
    · exact ⟨_, .refl, rfl, top, by rv_saved kept, rfl⟩
    · next above =>
      rv_window code ex
      have fine := (ok valid).resolve_left (by simpa using above)
      simp only [r21, fine, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, rfl, top, by rv_saved kept, rfl⟩
  | false =>
    obtain ⟨-, b1, b2⟩ := bad valid
    simp only [b1, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    simp only [r21, b2, decide_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, top, by rv_saved kept, rfl⟩

/-- DEFAULT skips the range tests. -/
theorem defaultSite (h : Point routine sp m rs g 252#64 t) (env : Env routine p sp t.mem)
    (type : g 21 = wide 0) :
    CheckedArrives p t (fun u => Point routine sp m rs g 522#64 u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  have r21 : r 21 = 0 := (kept 21 (by decide)).trans type
  rv_window code ex
  simp only [r21, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The hash type is passed to Write. -/
theorem typeSite (h : Point routine sp m rs g 282#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (type : g 21 = wide kind) :
    CheckedArrives p t (fun u => Call routine .write sp g
      (storeLE 1 t.mem (sp + 29#64) (wide kind)) (sp + ctxAt) 298#64 u ∧
        u.regs 11 = sp + 29#64 ∧ u.regs 12 = BitVec.ofNat 64 1) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r21 : r 21 = wide kind := (kept 21 (by decide)).trans type
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top, r21]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- For DEFAULT the hash type byte is zero. -/
theorem zeroTypeSite (h : Point routine sp m rs g 522#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .write sp g
      (storeLE 1 t.mem (sp + 29#64) 0) (sp + ctxAt) 538#64 u ∧
        u.regs 11 = sp + 29#64 ∧ u.regs 12 = BitVec.ofNat 64 1) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The version is passed to Write. -/
theorem versionSite (h : Point routine sp m rs g 298#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt)
    (header : g 8 = tx) (read : DataAccess p.readable (tx + 48#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp g
      (storeLE 4 t.mem (sp + 36#64) (signed (readLE t.mem (tx + 48#64) 4))) (sp + ctxAt) 312#64 u ∧
        u.regs 11 = sp + 36#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  rv_window code ex
  simp only [r8, signed_eq]
  refine ⟨read, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- For DEFAULT the version is passed by a second copy of the code. -/
theorem zeroVersionSite (h : Point routine sp m rs g 538#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt)
    (header : g 8 = tx) (read : DataAccess p.readable (tx + 48#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp g
      (storeLE 4 t.mem (sp + 36#64) (signed (readLE t.mem (tx + 48#64) 4))) (sp + ctxAt) 552#64 u ∧
        u.regs 11 = sp + 36#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  rv_window code ex
  simp only [r8, signed_eq]
  refine ⟨read, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The lock time is passed to Write. The sign of the hash type byte moves to
the whole register. -/
theorem lockSite (h : Point routine sp m rs g 312#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt)
    (header : g 8 = tx) (read : DataAccess p.readable (tx + 52#64) 4)
    (type : g 21 = wide kind) :
    CheckedArrives p t (fun u => Call routine .write sp (put g 21 (signs kind))
      (storeLE 4 t.mem (sp + 32#64) (signed (readLE t.mem (tx + 52#64) 4))) (sp + ctxAt) 334#64 u ∧
        u.regs 11 = sp + 32#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  have r21 : r 21 = wide kind := (kept 21 (by decide)).trans type
  rv_window code ex
  simp only [r8, signed_eq]
  refine ⟨read, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, r21, signs_eq]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_writes kept with [put_apply]⟩, rfl, rfl⟩

/-- For DEFAULT the lock time is stored before the output type. -/
theorem zeroLockSite (h : Point routine sp m rs g 552#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (header : g 8 = tx)
    (read : DataAccess p.readable (tx + 52#64) 4) :
    CheckedArrives p t (fun u => u.pc = here + 566#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = g j) ∧ u.mem = storeLE 8
        (storeLE 4 t.mem (sp + 32#64) (signed (readLE t.mem (tx + 52#64) 4))) (sp + 0#64) 1 ∧
      u.regs 10 = sp + ctxAt ∧ u.regs 11 = sp + 32#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  have zero : sp + 0#64 = sp := BitVec.add_zero sp
  rv_window code ex
  simp only [r8, top, signed_eq, zero]
  refine ⟨read, Env.put env code (by decide) ?_⟩
  clear code
  intro code
  replace code : Mapped here coreRV64SignatureHashSchnorr _ := code
  rv_window code ex
  simp only [top]
  refine Env.putFirst env code (by decide) fun _ => ?_
  exact ⟨_, .refl, rfl, top, by rv_saved kept, rfl, r24, rfl, rfl⟩

/-- The stored lock time is then passed to Write. -/
theorem zeroLockCall (h : Point routine sp m rs g 566#64 t) (env : Env routine p sp t.mem)
    (a0 : t.regs 10 = sp + ctxAt) (a1 : t.regs 11 = sp + 32#64)
    (a2 : t.regs 12 = BitVec.ofNat 64 4) :
    CheckedArrives p t (fun u => Call routine .write sp (put g 21 0) t.mem (sp + ctxAt) 572#64 u ∧
        u.regs 11 = sp + 32#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, a0, by rv_writes kept with [put_apply]⟩, a1, a2⟩

/-- The sign of the hash type byte selects the next block. -/
theorem anySite (h : Point routine sp m rs g 334#64 t) (env : Env routine p sp t.mem)
    (type : g 21 = signs kind) :
    CheckedArrives p t (fun u => Point routine sp m rs g
      (if anyoneCanPay kind then 338#64 else 572#64) u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  have r21 : r 21 = signs kind := (kept 21 (by decide)).trans type
  rv_window code ex
  simp only [r21, signs_any]
  cases anyoneCanPay kind <;> exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.SchnorrHash
