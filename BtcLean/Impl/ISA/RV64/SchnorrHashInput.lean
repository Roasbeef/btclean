import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.RV64.SchnorrHashOpening
import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The signed input in RV64 SignatureHashSchnorr

  With ANYONECANPAY the routine writes the outpoint, the spent output and
  the sequence number of the signed input. Otherwise it writes the index.


  Checked claims:
  * Each block passes the field from the record of the signed input.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Eval.WitnessHash (below saved_all signed signed_eq)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spots_mono)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cache tx row coin w : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {kind : UInt8} {i : Nat}

/-- The sign of the hash type selects the form of the field. -/
theorem inputSite (h : Point routine sp m rs g 384#64 t) (env : Env routine p sp t.mem)
    (type : g 21 = signs kind) :
    CheckedArrives p t (fun u => Point routine sp m rs g
      (if anyoneCanPay kind then 628#64 else 388#64) u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  have r21 : r 21 = signs kind := (kept 21 (by decide)).trans type
  rv_window code ex
  simp only [r21, signs_under]
  cases anyoneCanPay kind <;> exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The input index is passed to Write. -/
theorem indexSite (h : Point routine sp m rs g 388#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (index : g 22 = w) :
    CheckedArrives p t (fun u => Call routine .write sp g (storeLE 4 t.mem (sp + 44#64) w)
      (sp + ctxAt) 400#64 u ∧ u.regs 11 = sp + 44#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r22 : r 22 = w := (kept 22 (by decide)).trans index
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top, r22]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The live registers once the record is located. -/
def located (g : Nat → Word) (i : Nat) (row : Word) : Nat → Word :=
  put (put g 21 (word (104 * i))) 22 row

/-- The outpoint hash is passed to Write. -/
theorem outpointSite (h : Point routine sp m rs g 628#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (header : g 8 = tx) (index : g 26 = word i)
    (rows : readLE t.mem tx 8 + word (104 * i) = row) (read : DataAccess p.readable tx 8) :
    CheckedArrives p t (fun u => Call routine .write sp (located g i row) t.mem (sp + ctxAt)
      654#64 u ∧ u.regs 11 = row ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  have r26 : r 26 = word i := (kept 26 (by decide)).trans index
  replace rows : readLE mem tx 8 + word (104 * i) = row := rows
  have times : word i * 104 = word (104 * i) := by
    rw [BitVec.mul_comm]
    exact (BitVec.ofNat_mul 104 i).symm
  rv_window code ex
  simp only [r8, r26, times, rows]
  exact ⟨read, _, .refl,
    ⟨rfl, rfl, top, rfl, r24, by rv_writes kept with [located, put_apply]⟩, rfl, rfl⟩

/-- The output number is passed to Write. -/
theorem voutSite (h : Point routine sp m rs g 654#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (at_ : g 22 = row) (read : DataAccess p.readable (row + 32#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp g
      (storeLE 4 t.mem (sp + 52#64) (signed (readLE t.mem (row + 32#64) 4))) (sp + ctxAt)
        670#64 u ∧ u.regs 11 = sp + 52#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r22 : r 22 = row := (kept 22 (by decide)).trans at_
  rv_window code ex
  simp only [r22, signed_eq]
  refine ⟨read, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The spent output is passed to the output serializer. -/
theorem coinSite (h : Point routine sp m rs g 670#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) (index : g 26 = word i)
    (rows : readLE t.mem (cache + 264#64) 8 + word (40 * i) = coin)
    (read : DataAccess p.readable (cache + 264#64) 8) (first : DataAccess p.readable coin 8) :
    CheckedArrives p t (fun u => Call routine .output sp g t.mem (sp + ctxAt) 694#64 u ∧
      u.regs 11 = readLE t.mem coin 8 ∧ u.regs 12 = coin + 8#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r18 : r 18 = cache := (kept 18 (by decide)).trans hashes
  have r26 : r 26 = word i := (kept 26 (by decide)).trans index
  replace rows : readLE mem (cache + 264) 8 + word (40 * i) = coin := rows
  have next : readLE mem (cache + 264) 8 + (word (40 * i) + 8) = coin + 8#64 := by
    rw [← BitVec.add_assoc, rows]
    rfl
  rv_window code ex
  simp only [r18, r24, r26, scale, rows, next]
  exact ⟨read, first, _, .refl, ⟨rfl, rfl, top, rfl, rfl, by rv_saved kept⟩, rfl, rfl⟩

/-- The sequence number is passed to Write. -/
theorem sequenceSite (h : Point routine sp m rs g 694#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (header : g 8 = tx) (offset : g 21 = word (104 * i))
    (rows : readLE t.mem tx 8 + word (104 * i) = row) (read : DataAccess p.readable tx 8)
    (field : DataAccess p.readable (row + 72#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp g
      (storeLE 4 t.mem (sp + 40#64) (signed (readLE t.mem (row + 72#64) 4))) (sp + ctxAt)
        712#64 u ∧ u.regs 11 = sp + 40#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r8 : r 8 = tx := (kept 8 (by decide)).trans header
  have r21 : r 21 = word (104 * i) := (kept 21 (by decide)).trans offset
  replace rows : readLE mem tx 8 + word (104 * i) = row := rows
  have next : readLE mem tx 8 + (word (104 * i) + 72) = row + 72#64 := by
    rw [← BitVec.add_assoc, rows]
    rfl
  rv_window code ex
  simp only [r8, r21, rows, next, signed_eq]
  refine ⟨read, field, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- Both forms go on with the annex. -/
theorem inputJump (h : Point routine sp m rs g 712#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 400#64 u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.SchnorrHash
