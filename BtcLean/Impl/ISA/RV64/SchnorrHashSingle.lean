import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.Core.VectorCount
import BtcLean.Impl.ISA.RV64.SchnorrHashOpening
import BtcLean.Impl.ISA.RV64.WitnessHashFields
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The signed output in RV64 SignatureHashSchnorr

  For SINGLE the routine writes the hash of the output with the index of
  the signed input. The caller's execution data caches this hash. If the
  cache is empty the routine computes it in a second context and stores
  it with its flag.


  Checked claims:
  * An index without an output leads to the return of false.
  * The serializer and memcpy get the addresses that the cache needs.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Eval.WitnessHash (below saved_all wipe context codeAway)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spots_mono)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx exec row src dst w : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {i n : Nat}

/-- The first slot tells whether the hash of one output follows. -/
theorem singleSite (h : Point routine sp m rs g 406#64 t) (env : Env routine p sp t.mem)
    (slot : readLE t.mem (sp + 0#64) 8 = w) :
    CheckedArrives p t (fun u => Point routine sp m rs g
      (if w == 3 then 714#64 else 414#64) u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  replace slot : readLE mem sp 8 = w := by rwa [BitVec.add_zero] at slot
  rv_window code ex
  simp only [top, slot]
  refine ⟨env.first (by decide), ?_⟩
  cases w == 3 <;> exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- An index without an output leads to the return of false. Otherwise
the flag of the cache selects the next block. -/
theorem cacheSite (h : Point routine sp m rs g 714#64 t) (env : Env routine p sp t.mem)
    (header : g 8 = tx) (index : g 26 = word i) (data : g 19 = exec) (valid : i < 2 ^ 15)
    (first : DataAccess p.readable (tx + 24#64) 8) (last : DataAccess p.readable (tx + 32#64) 8)
    (gap : (readLE t.mem (tx + 32#64) 8).toNat = (readLE t.mem (tx + 24#64) 8).toNat + 40 * n)
    (small : n ≤ 2 ^ 17) (factor : DataAccess p.readable coreRV64InverseFiveBase 8)
    (inverse : readLE t.mem coreRV64InverseFiveBase 8 = 14757395258967641293)
    (flag : DataAccess p.readable (exec + 120#64) 1) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧ if i < n then
      Point routine sp m rs (put g 18 (exec + 88#64))
        (if readLE t.mem (exec + 120#64) 1 == 0 then 830#64 else 748#64) u
      else Point routine sp m rs g 132#64 u) := by
  schnorr_open h env t as r mem top kept change code ex
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  have r19 : r 19 = exec := (kept 19 (by decide)).trans data
  have r26 : r 26 = word i := (kept 26 (by decide)).trans index
  replace gap : (readLE mem (tx + 32) 8).toNat = (readLE mem (tx + 24) 8).toNat + 40 * n := gap
  replace factor : DataAccess p.readable (here + 2769864#64) 8 := factor
  replace inverse : readLE mem (here + 2769864#64) 8 = 14757395258967641293 := inverse
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have num : (word i).toNat = i := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rv_window code ex
  simp only [r8, r26]
  refine ⟨first, last, factor, ?_⟩
  rw [inverse, Core.VectorCount.outputs gap small, size, num]
  by_cases lt : i < n
  · simp only [lt, show ¬n ≤ i by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    simp only [r19]
    refine ⟨flag, ?_⟩
    change CheckedArrives p ⟨if readLE mem (exec + 120#64) 1 == 0 then _ else _, _, _⟩ _
    cases readLE mem (exec + 120#64) 1 == 0 <;>
      exact ⟨_, .refl, rfl, rfl, top, by rv_writes kept with [put_apply], change⟩
  · simp only [lt, show n ≤ i by omega, decide_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, rfl, top, by rv_saved kept, change⟩

/-- The cached hash is passed to Write. -/
theorem cachedSite (h : Point routine sp m rs g 748#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (data : g 18 = src) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 760#64 u ∧
      u.regs 11 = src ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r18 : r 18 = src := (kept 18 (by decide)).trans data
  rv_window code ex
  simp only [r18]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The code goes on with the tapscript fields. -/
theorem singleJump (h : Point routine sp m rs g 760#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 414#64 u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The second context is cleared and passed to its constructor. -/
theorem secondSite (h : Point routine sp m rs g 830#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Call routine .construct sp (put g 21 (sp + 224#64))
      (wipe t.mem sp (context 224#64)) (sp + 224#64) 866#64 u ∧ True) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, by rv_writes kept with [put_apply]⟩, trivial⟩

/-- The output is passed to the output serializer. -/
theorem rowSite (h : Point routine sp m rs g 866#64 t) (env : Env routine p sp t.mem)
    (ctx : g 21 = sp + 224#64) (header : g 8 = tx) (index : g 26 = word i)
    (rows : readLE t.mem (tx + 24#64) 8 + word (40 * i) = row)
    (read : DataAccess p.readable (tx + 24#64) 8) (first : DataAccess p.readable row 8) :
    CheckedArrives p t (fun u => Call routine .output sp g t.mem (sp + 224#64) 888#64 u ∧
      u.regs 11 = readLE t.mem row 8 ∧ u.regs 12 = row + 8#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r21 : r 21 = sp + 224#64 := (kept 21 (by decide)).trans ctx
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  have r26 : r 26 = word i := (kept 26 (by decide)).trans index
  replace rows : readLE mem (tx + 24) 8 + word (40 * i) = row := rows
  have next : readLE mem (tx + 24) 8 + (word (40 * i) + 8) = row + 8#64 := by
    rw [← BitVec.add_assoc, rows]
    rfl
  rv_window code ex
  simp only [r8, r21, r26, scale, rows, next]
  exact ⟨read, first, _, .refl, ⟨rfl, rfl, top, rfl, rfl, by rv_saved kept⟩, rfl, rfl⟩

/-- The digest buffer is cleared and passed to Finalize. -/
theorem digestSite (h : Point routine sp m rs g 888#64 t) (env : Env routine p sp t.mem)
    (ctx : g 21 = sp + 224#64) :
    CheckedArrives p t (fun u => Call routine .finalize sp (put g 8 (sp + 56#64))
      (wipe t.mem sp [56#64, 64#64, 72#64, 80#64]) (sp + 224#64) 906#64 u ∧
        u.regs 11 = sp + 56#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r21 : r 21 = sp + 224#64 := (kept 21 (by decide)).trans ctx
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r21, by rv_writes kept with [put_apply]⟩, rfl⟩

/-- The digest is passed to memcpy. The cache is still empty. -/
theorem fillSite (h : Point routine sp m rs g 906#64 t) (env : Env routine p sp t.mem)
    (from_ : g 8 = src) (to_ : g 18 = dst) (data : g 19 = exec)
    (flag : DataAccess p.readable (exec + 120#64) 1)
    (empty : readLE t.mem (exec + 120#64) 1 = 0) :
    CheckedArrives p t (fun u => Call routine .copy sp g t.mem dst 938#64 u ∧
      u.regs 11 = src ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r8 : r 8 = src := (kept 8 (by decide)).trans from_
  have r18 : r 18 = dst := (kept 18 (by decide)).trans to_
  have r19 : r 19 = exec := (kept 19 (by decide)).trans data
  replace empty : readLE mem (exec + 120) 1 = 0 := empty
  rv_window code ex
  simp only [r19, empty]
  refine ⟨flag, ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  rv_window code ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, r18, by rv_saved kept⟩, r8, rfl⟩

/-- The flag of the cache is set. -/
theorem flagSite (h : Point routine sp m rs g 938#64 t) (env : Env routine p sp t.mem)
    (data : g 19 = exec) (flag : DataAccess p.writable (exec + 120#64) 1) :
    CheckedArrives p t (fun u => u.pc = here + 748#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = g j) ∧ u.mem = storeLE 1 t.mem (exec + 120#64) 1) := by
  schnorr_open h env t as r mem top kept change code ex
  have r19 : r 19 = exec := (kept 19 (by decide)).trans data
  rv_window code ex
  simp only [r19]
  refine ⟨flag, ?_⟩
  replace code : Mapped here coreRV64SignatureHashSchnorr
    (storeLE 1 mem (exec + 120#64) 1) := code.afterStore 1 1 (codeAway flag.2 ex.2)
  rv_window code ex
  exact ⟨_, .refl, rfl, top, by rv_writes kept with [put_apply], rfl⟩

end BtcLean.Impl.ISA.RV64.SchnorrHash
