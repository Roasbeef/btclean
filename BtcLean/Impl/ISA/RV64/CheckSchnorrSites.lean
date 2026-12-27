import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.RV64.CheckSchnorrFrame
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.RV64.WitnessHashPair
import BtcLean.Impl.ISA.RV64.XOnlyCtorFrame
import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.RV64.XOnlyVerifyFrame

/-!
  # The calls of RV64 CheckSchnorrSignature

  The function copies the key into a local object. It takes the hash type
  from the last byte of a long signature, asks for the signature hash and
  verifies the signature with the local key.

  Checked claims:
  * Each block passes the documented arguments and keeps the live
    registers.
  * A zero byte as explicit hash type and an undefined hash lead to the
    same error block.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Core.Bip341 (wide)
open Eval.WitnessHash (below saved_all wipe wipe_changes)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- Take a point of the function apart. -/
scoped macro "check_open " h:ident env:ident t:ident " as " r:ident mem:ident top:ident
    kept:ident change:ident code:ident ex:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, $r:ident, $mem:ident⟩ := $t
     obtain ⟨at_, $top:ident, $kept:ident, $change:ident⟩ := $h
     replace at_ : pc = _ := at_
     subst at_
     replace $top : $r 2 = _ := $top
     replace $kept : ∀ j ∈ CoreSha.saved, $r j = _ := $kept
     have $code:ident : BtcLean.Impl.Btcd.RiscV.Text.Mapped here
       BtcLean.Impl.ISA.EvalImages.coreRV64CheckSchnorrSignature $mem := Env.text $env |>.1
     have $ex:ident := Env.text $env |>.2))

variable {p : Permissions} {sp this sig key exec cache tx : Word} {m : Memory}
  {rs : List (Word × Nat)} {g : Nat → Word} {t : State} {kind : UInt8}

/-- Both lengths call the constructor for the local key. -/
theorem keySite (long : Bool) (h : Point routine sp m rs g (if long then 138#64 else 260#64) t)
    (env : Env routine p sp t.mem) (keyAt : t.regs 13 = key) :
    CheckedArrives p t (fun u => u.pc = XOnly.ctorBase ∧ u.mem = t.mem ∧
      u.regs 1 = here + (if long then 154#64 else 276#64) ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = put g 22 (sp + 56#64) j) ∧
      u.regs 10 = sp + 56#64 ∧ u.regs 11 = key ∧ u.regs 12 = 32) := by
  check_open h env t as r mem top kept change code ex
  replace keyAt : r 13 = key := keyAt
  cases long
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    rv_window code ex
    simp only [top]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, top, by rv_writes kept with [put_apply],
      rfl, keyAt, rfl⟩

/-- The last byte of a long signature is the hash type. Zero is an error. -/
theorem typeSite (h : Point routine sp m rs g 154#64 t) (env : Env routine p sp t.mem)
    (sigAt : g 20 = sig) (area : Span p.readable (sig + 64#64) 1)
    (byte : readLE t.mem (sig + 64#64) 1 = wide kind) :
    CheckedArrives p t (fun u => Point routine sp m rs g (if kind = 0 then 246#64 else 160#64) u ∧
      u.mem = t.mem ∧ (kind ≠ 0 → u.regs 14 = wide kind)) := by
  check_open h env t as r mem top kept change code ex
  have r20 : r 20 = sig := (kept 20 (by decide)).trans sigAt
  rv_window code ex
  simp only [r20]
  refine ⟨⟨Nat.mod_one _, area⟩, ?_⟩
  replace byte : readLE mem (sig + 64) 1 = wide kind := byte
  have zero : (wide kind == 0) = decide (kind = 0) := by
    have : wide kind = 0 ↔ kind = 0 := by
      constructor
      · intro eq
        have := congrArg (BitVec.truncate 8) eq
        apply UInt8.toBitVec_inj.mp
        simpa [wide] using this
      · rintro rfl; rfl
    rw [Bool.eq_iff_iff]
    simpa using this
  rw [byte, zero]
  by_cases none : kind = 0
  · simp only [none, decide_true, ↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, by simp⟩
  · simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, fun _ => rfl⟩

private theorem low (x : Word) :
    ((x.truncate 32).signExtend 64).truncate 32 = x.truncate 32 := by
  ext i lt
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [lt, show i < 64 by omega]

/-- The function passes its fields to the signature hash. -/
theorem hashSite (long : Bool) (h : Point routine sp m rs g (if long then 160#64 else 276#64) t)
    (env : Env routine p sp t.mem) (thisAt : g 8 = this) (execAt : g 9 = exec)
    (even : this.toNat % 8 = 0) (area : Span p.readable this 40)
    (apart : DisjointRead (sp + 88#64) 32 this 40)
    (body : readLE t.mem (this + 8#64) 8 = tx) (data : readLE t.mem (this + 32#64) 8 = cache)
    (some : cache ≠ 0) :
    CheckedArrives p t (fun u => u.pc = coreRV64SignatureHashSchnorrBase ∧
      u.mem = wipe t.mem sp [88#64, 96#64, 104#64, 112#64] ∧ u.regs 1 = here + 198#64 ∧
      u.regs 2 = sp ∧ (∀ j ∈ saved, u.regs j = put g 23 (sp + 88#64) j) ∧
      u.regs 10 = sp + 88#64 ∧ u.regs 11 = exec ∧ u.regs 12 = tx ∧
      (u.regs 13).truncate 32 = (readLE t.mem (this + 20#64) 4).truncate 32 ∧
      u.regs 14 = (if long then t.regs 14 else 0) ∧ u.regs 15 = g 19 ∧ u.regs 16 = cache) := by
  check_open h env t as r mem top kept change code ex
  have r8 : r 8 = this := (kept 8 (by decide)).trans thisAt
  have r9 : r 9 = exec := (kept 9 (by decide)).trans execAt
  have fresh := wipe_changes (sp := sp) (z := (88#64, 32))
    (os := [88#64, 96#64, 104#64, 112#64]) (by decide) mem
  have stay (o k : Nat) (fit : o + k ≤ 40) := fresh.read
    (Clear.single (apart.field o k fit))
  have w8 := stay 8 8 (by decide)
  have w20 := stay 20 4 (by decide)
  have w16 := stay 16 4 (by decide)
  simp only [wipe, List.foldl_cons, List.foldl_nil] at w8 w16 w20 ⊢
  have live32 : DataAccess p.readable (this + 32) 8 := ⟨by bv_omega, area.field 32 8 (by decide)⟩
  have live8 : DataAccess p.readable (this + 8) 8 := ⟨by bv_omega, area.field 8 8 (by decide)⟩
  have live16 : DataAccess p.readable (this + 16) 4 := ⟨by bv_omega, area.field 16 4 (by decide)⟩
  have live20 : DataAccess p.readable (this + 20) 4 := ⟨by bv_omega, area.field 20 4 (by decide)⟩
  replace data : readLE mem (this + 32) 8 = cache := data
  replace body : readLE mem (this + 8) 8 = tx := body
  have found : (cache != 0) = true := by simpa using some
  have absent : (cache == 0) = false := by simpa using some
  replace w8 := w8.trans body
  have version := kept 19 (by decide)
  cases long
  · simp only [↓reduceIte, Bool.false_eq_true]
    rv_window code ex
    simp only [r8, data]
    refine ⟨live32, ?_⟩
    rv_store env code ex here coreRV64CheckSchnorrSignature with [top]
    simp only [r8, found, ↓reduceIte, BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨live16, ?_⟩
    rv_window code ex
    simp only [r8]
    refine ⟨live20, live8, _, .refl, by dsimp only; decide, rfl, rfl, top,
      by rv_writes kept with [put_apply, top], ?_, r9, w8, ?_, rfl, version, rfl⟩
    · exact congrArg (fun x : Word => x + 88#64) top
    · exact (low _).trans (congrArg (BitVec.truncate 32) w20)
  · simp only [↓reduceIte]
    rv_window code ex
    simp only [r8, data]
    refine ⟨live32, ?_⟩
    rv_store env code ex here coreRV64CheckSchnorrSignature with [top]
    simp only [r8, absent, Bool.false_eq_true, ↓reduceIte]
    refine ⟨live16, ?_⟩
    rv_window code ex
    simp only [r8]
    refine ⟨live20, live8, _, .refl, by dsimp only; decide, rfl, rfl, top,
      by rv_writes kept with [put_apply, top], ?_, r9, w8, ?_, rfl, version, rfl⟩
    · exact congrArg (fun x : Word => x + 88#64) top
    · exact (low _).trans (congrArg (BitVec.truncate 32) w20)

/-- An undefined hash is an error. Otherwise the function finds its own
verifier in the virtual table and calls the method of the key. -/
theorem verifySite {table : Word} (h : Point routine sp m rs g 198#64 t)
    (env : Env routine p sp t.mem) (one : t.regs 10 = 1) (thisAt : g 8 = this)
    (sigAt : g 20 = sig) (keyAt : g 22 = sp + 56#64) (hash : g 23 = sp + 88#64)
    (even : this.toNat % 8 = 0) (area : Span p.readable this 8)
    (first : readLE t.mem this 8 = table) (entry : DataAccess p.readable (table + 56#64) 8)
    (method : readLE t.mem (table + 56#64) 8 = coreRV64VerifySchnorrSignatureBase) :
    CheckedArrives p t (fun u => u.pc = XOnly.verifyBase ∧ u.mem = t.mem ∧
      u.regs 1 = here + 230#64 ∧ u.regs 2 = sp ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.regs 10 = sp + 56#64 ∧ u.regs 11 = sp + 88#64 ∧ u.regs 12 = sig ∧ u.regs 13 = 64) := by
  check_open h env t as r mem top kept change code ex
  replace one : r 10 = 1 := one
  replace first : readLE mem this 8 = table := first
  replace method : readLE mem (table + 56) 8 = coreRV64VerifySchnorrSignatureBase := method
  have r8 : r 8 = this := (kept 8 (by decide)).trans thisAt
  have r20 : r 20 = sig := (kept 20 (by decide)).trans sigAt
  have r22 : r 22 = sp + 56#64 := (kept 22 (by decide)).trans keyAt
  have r23 : r 23 = sp + 88#64 := (kept 23 (by decide)).trans hash
  rv_window code ex
  simp (config := { decide := true }) only [one, ↓reduceIte]
  rv_window code ex
  simp only [r8, first, method]
  have own : (coreRV64VerifySchnorrSignatureBase !=
      here + (202#64 + (-8192 + 1868))) = false := by decide
  simp only [own, Bool.false_eq_true, ↓reduceIte]
  replace area : DataAccess p.readable this 8 := ⟨even, area⟩
  refine ⟨area, entry, ?_⟩
  rv_window code ex
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, top, by rv_saved kept, r22, r23, r20, rfl⟩

/-- A class with its own verifier is called through the virtual table. -/
theorem cachedSite {table data : Word} (h : Point routine sp m rs g 198#64 t)
    (env : Env routine p sp t.mem) (one : t.regs 10 = 1) (thisAt : g 8 = this)
    (keyAt : g 22 = sp + 56#64) (hash : g 23 = sp + 88#64)
    (own : readLE t.mem (sp + 16#64) 8 = data)
    (even : this.toNat % 8 = 0) (area : Span p.readable this 8)
    (first : readLE t.mem this 8 = table) (entry : DataAccess p.readable (table + 56#64) 8)
    (method : readLE t.mem (table + 56#64) 8 = coreRV64CachingVerifySchnorrSignatureBase) :
    CheckedArrives p t (fun u => u.pc = coreRV64CachingVerifySchnorrSignatureBase ∧
      u.mem = t.mem ∧ u.regs 1 = here + 358#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = g j) ∧ u.regs 10 = this ∧ u.regs 11 = data ∧ u.regs 12 = 64 ∧
      u.regs 13 = sp + 56#64 ∧ u.regs 14 = sp + 88#64) := by
  check_open h env t as r mem top kept change code ex
  replace one : r 10 = 1 := one
  replace first : readLE mem this 8 = table := first
  replace method : readLE mem (table + 56) 8 = coreRV64CachingVerifySchnorrSignatureBase := method
  replace own : readLE mem (sp + 16) 8 = data := own
  have r8 : r 8 = this := (kept 8 (by decide)).trans thisAt
  have r22 : r 22 = sp + 56#64 := (kept 22 (by decide)).trans keyAt
  have r23 : r 23 = sp + 88#64 := (kept 23 (by decide)).trans hash
  rv_window code ex
  simp (config := { decide := true }) only [one, ↓reduceIte]
  rv_window code ex
  simp only [r8, first, method]
  have differ : (coreRV64CachingVerifySchnorrSignatureBase !=
      here + (202#64 + (-8192 + 1868))) = true := by decide
  simp only [differ, ↓reduceIte]
  replace area : DataAccess p.readable this 8 := ⟨even, area⟩
  refine ⟨area, entry, ?_⟩
  rv_window code ex
  simp only [top, own]
  exact ⟨env.get (by decide), _, .refl, by dsimp only; decide, rfl, rfl, top, by rv_saved kept,
    r8, rfl, rfl, r22, r23⟩

/-- Its answer goes to the same place as the one of the method of the key. -/
theorem joinSite (h : Point routine sp m rs g 358#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 230#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = t.regs 10) := by
  check_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- An undefined hash leads to the error block. -/
theorem hashFailed (h : Point routine sp m rs g 198#64 t) (env : Env routine p sp t.mem)
    (zero : t.regs 10 = 0) :
    CheckedArrives p t (fun u => Point routine sp m rs g 246#64 u ∧ u.mem = t.mem) := by
  check_open h env t as r mem top kept change code ex
  replace zero : r 10 = 0 := zero
  rv_window code ex
  simp (config := { decide := true }) only [zero, ↓reduceIte]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The memory after an error. A null pointer receives no error code. -/
def failed (m : Memory) (err code : Word) : Memory := if err = 0 then m else storeLE 4 m err code

/-- The code of the error in each error block. The last block follows a
rejected signature. -/
def reason (off : Word) : Word := if off = 88#64 then 0x2c else if off = 246#64 then 0x2d else 0x2e

/-- An error block stores its code through the pointer and gives a false
result. -/
theorem errorSite {off err : Word} (h : Point routine sp m rs g off t)
    (env : Env routine p sp t.mem) (which : off = 88#64 ∨ off = 246#64 ∨ off = 230#64)
    (given : off = 88#64 → t.regs 17 = err) (rejected : off = 230#64 → t.regs 10 = 0)
    (errAt : g 18 = err) (area : err ≠ 0 → DataAccess p.writable err 4) :
    CheckedArrives p t (fun u => u.pc = here + 100#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = g j) ∧ u.mem = failed t.mem err (reason off)) := by
  check_open h env t as r mem top kept change code ex
  have r18 : r 18 = err := (kept 18 (by decide)).trans errAt
  rcases which with rfl | rfl | rfl
  · have r17 : r 17 = err := given rfl
    rv_window code ex
    by_cases null : err = 0
    · simp (config := { decide := true }) only [r17, null, ↓reduceIte]
      exact ⟨_, .refl, rfl, top, by rv_saved kept, by simp [failed]⟩
    · have go : (r 17 == 0) = false := by simpa [r17] using null
      simp only [go, Bool.false_eq_true, ↓reduceIte]
      rv_window code ex
      simp only [r17]
      exact ⟨area null, _, .refl, rfl, top, by rv_saved kept,
        by unfold failed; rw [ite_eq_right null]; rfl⟩
  · rv_window code ex
    by_cases null : err = 0
    · simp (config := { decide := true }) only [r18, null, ↓reduceIte]
      exact ⟨_, .refl, rfl, top, by rv_saved kept, by simp [failed]⟩
    · have go : (r 18 == 0) = false := by simpa [r18] using null
      simp only [go, Bool.false_eq_true, ↓reduceIte]
      rv_window code ex
      simp only [r18]
      refine ⟨area null, ?_⟩
      replace code := code.afterStore 4 (45 : Word) (Eval.WitnessHash.codeAway (area null).2 ex.2)
      rv_window code ex
      exact ⟨_, .refl, rfl, top, by rv_saved kept,
        by unfold failed; rw [ite_eq_right null]; rfl⟩
  · have zero : r 10 = 0 := rejected rfl
    rv_window code ex
    simp (config := { decide := true }) only [zero, ↓reduceIte]
    rv_window code ex
    by_cases null : err = 0
    · simp (config := { decide := true }) only [r18, null, ↓reduceIte]
      exact ⟨_, .refl, rfl, top, by rv_saved kept, by simp [failed]⟩
    · have go : (r 18 == 0) = false := by simpa [r18] using null
      simp only [go, Bool.false_eq_true, ↓reduceIte]
      rv_window code ex
      simp only [r18]
      refine ⟨area null, ?_⟩
      replace code := code.afterStore 4 (46 : Word) (Eval.WitnessHash.codeAway (area null).2 ex.2)
      rv_window code ex
      exact ⟨_, .refl, rfl, top, by rv_saved kept,
        by unfold failed; rw [ite_eq_right null]; rfl⟩

/-- A good signature gives a true result. -/
theorem goodSite (h : Point routine sp m rs g 230#64 t) (env : Env routine p sp t.mem)
    (one : t.regs 10 = 1) :
    CheckedArrives p t (fun u => Point routine sp m rs g 102#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = 1) := by
  check_open h env t as r mem top kept change code ex
  replace one : r 10 = 1 := one
  rv_window code ex
  simp (config := { decide := true }) only [one, ↓reduceIte]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, one⟩

end BtcLean.Impl.ISA.RV64.CheckSchnorr
