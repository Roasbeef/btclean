import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.X86.SchnorrHashModes
import BtcLean.Impl.ISA.X86.SchnorrHashOpening

/-!
  # The signed input in x86-64 SignatureHashSchnorr

  With ANYONECANPAY the routine writes the outpoint, the spent output and
  the sequence number of the signed input. Otherwise it writes the index.

  Checked claims:
  * Each block passes the field from the record of the signed input.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot (anyoneCanPay)
open Core.Bip341 (wide scale)
open Eval.WitnessHash (below saved saved_all)
open Hasher
open StackBlock (spots spots_mono spotStore)
open CoreSha (library)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs cache tx row coin : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {kind : UInt8} {i : Nat}

/-- The sign of the hash type selects the form of the field. The index
returns to its register. -/
theorem inputTest (h : Point routine sp fs m rs g 608#64 t) (env : Env routine p sp t.mem)
    (slot : readLE t.mem (sp + 40#64) 1 = wide kind) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g
      (if anyoneCanPay kind then 1056#64 else 623#64) u ∧ u.mem = t.mem ∧
        u.regs 1 = resize false (readLE t.mem (sp + 32#64) 4)) := by
  x86_open h env t as r f mem top kept df change code ex
  replace slot : readLE mem (sp + 40) 1 = wide kind := slot
  x86_block code
  simp only [top, zeroAdd, slot]
  refine ⟨env.load 40#64 1 (by decide), env.load 32#64 4 (by decide), ?_⟩
  rw [sign_shift]
  cases anyoneCanPay kind <;>
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
      rfl, rfl⟩

/-- The input index is passed to Write. -/
theorem indexSite (h : Point routine sp fs m rs g 623#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 68#64) (t.regs 1)) (sp + ctxAt) 647#64 u ∧
        u.regs 6 = sp + 68#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The code multiplies the index by the size of an input record. -/
theorem input_scale (i : Nat) :
    (word i + (word i + word i <<< 1) <<< 2) <<< 3 = word (104 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- It multiplies it by the size of an output record. -/
theorem output_scale (i : Nat) : (word i + word i <<< 2) <<< 3 = word (40 * i) := by
  rw [BitVec.add_comm, scale]

/-- The offset and the address of the record in their slots. -/
def located (m : Memory) (sp : Word) (i : Nat) (row : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 40#64) (word (104 * i))) (sp + 32#64) row

/-- The outpoint hash is passed to Write. -/
theorem outpointSite (h : Point routine sp fs m rs g 1056#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (header : g 3 = tx) (index : g 13 = word i)
    (rows : readLE t.mem tx 8 + word (104 * i) = row) (read : UserSpan p.readable tx 8) :
    CheckedArrives p t (fun u => Call routine .write sp fs g (located t.mem sp i row)
      (sp + ctxAt) 1101#64 u ∧ u.regs 6 = row ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  have r13 : r 13 = word i := (kept 13 (by decide)).trans index
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  replace rows : readLE mem tx 8 + word (104 * i) = row := rows
  x86_block code
  simp only [top, zeroAdd, addZero, ctx, r3, r13, input_scale]
  rw [BitVec.add_comm (word (104 * i)), rows]
  refine ⟨env.load 8#64 8 (by decide), read, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The output number is passed to Write. -/
theorem voutSite (h : Point routine sp fs m rs g 1101#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (at_ : readLE t.mem (sp + 32#64) 8 = row)
    (read : UserSpan p.readable (row + 32#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 76#64) (resize false (readLE t.mem (row + 32#64) 4))) (sp + ctxAt)
        1133#64 u ∧ u.regs 6 = sp + 76#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  replace at_ : readLE mem (sp + 32) 8 = row := at_
  x86_block code
  simp only [top, zeroAdd, ctx, at_]
  refine ⟨env.load 32#64 8 (by decide), env.load 8#64 8 (by decide), read, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The spent output is passed to the output serializer. -/
theorem coinSite (h : Point routine sp fs m rs g 1133#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (hashes : g 14 = cache)
    (index : g 13 = word i) (rows : readLE t.mem (cache + 264#64) 8 + word (40 * i) = coin)
    (read : UserSpan p.readable (cache + 264#64) 8) (first : UserSpan p.readable coin 8) :
    CheckedArrives p t (fun u => Call routine .output sp fs (put g 14 (sp + ctxAt)) t.mem
      (sp + ctxAt) 1169#64 u ∧ u.regs 6 = readLE t.mem coin 8 ∧ u.regs 2 = coin + 8#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = cache := (kept 14 (by decide)).trans hashes
  have r13 : r 13 = word i := (kept 13 (by decide)).trans index
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  replace rows : readLE mem (cache + 264) 8 + word (40 * i) = coin := rows
  have next : readLE mem (cache + 264) 8 + (word (40 * i) + 8) = coin + 8#64 := by
    rw [← BitVec.add_assoc, rows]
    rfl
  x86_block code
  simp only [top, zeroAdd, addZero, ctx, r14, r13, output_scale, next, rows]
  exact ⟨read, env.load 8#64 8 (by decide), first, env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, rfl, by x86_kept kept with []⟩, rfl, rfl⟩

/-- The sequence number is passed to Write. -/
theorem sequenceSite (h : Point routine sp fs m rs g 1169#64 t) (env : Env routine p sp t.mem)
    (ctx : g 14 = sp + ctxAt) (header : g 3 = tx)
    (offset : readLE t.mem (sp + 40#64) 8 = word (104 * i))
    (rows : readLE t.mem tx 8 + word (104 * i) = row) (read : UserSpan p.readable tx 8)
    (field : UserSpan p.readable (row + 72#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 64#64) (resize false (readLE t.mem (row + 72#64) 4))) (sp + ctxAt)
        1203#64 u ∧ u.regs 6 = sp + 64#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  have r14 : r 14 = sp + ctxAt := (kept 14 (by decide)).trans ctx
  have r3 : r 3 = tx := (kept 3 (by decide)).trans header
  replace offset : readLE mem (sp + 40) 8 = word (104 * i) := offset
  replace rows : readLE mem tx 8 + word (104 * i) = row := rows
  have next : readLE mem tx 8 + (word (104 * i) + 72) = row + 72#64 := by
    rw [← BitVec.add_assoc, rows]
    rfl
  x86_block code
  simp only [top, zeroAdd, addZero, r14, r3, offset, next]
  refine ⟨read, env.load 40#64 8 (by decide), field, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- Both forms go on with the annex. -/
theorem inputJump (h : Point routine sp fs m rs g 1203#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 647#64 u ∧ u.mem = t.mem) := by
  x86_open h env t as r f mem top kept df change code ex
  x86_block code
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl⟩

end BtcLean.Impl.ISA.X86.SchnorrHash
