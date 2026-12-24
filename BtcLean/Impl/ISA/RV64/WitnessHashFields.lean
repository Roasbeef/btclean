import BtcLean.Impl.ISA.RV64.WitnessHashStage

/-!
  # The eleven writes of the RV64 BIP143 preimage

  From +1436 to +1644 SignatureHash passes each field of the preimage
  to the hash context. Four-byte fields and the amount go through a
  local copy. The three cached hashes, the outpoint hash and the script
  are passed in place.

  Checked claims:
  * Every site reaches its linked service with the documented source,
    length and return address.
  * A site writes at most its own temporary.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State}

/-- The hash context starts 504 bytes above the stack pointer. -/
def ctxAt : Word := 504#64

/-- A 32-bit load extends the sign of its value. -/
def signed (x : Word) : Word := BitVec.signExtend 64 (BitVec.truncate 32 x)

/-- The extension as it appears after a load or a 32-bit operation. -/
theorem signed_eq (x : Word) : BitVec.signExtend 64 (BitVec.truncate 32 x) = signed x := rfl

/-- The extension keeps the 32 bits that were read. -/
theorem signed_low (x : Word) : (signed x).truncate 32 = x.truncate 32 := by
  unfold signed
  bv_decide

/-- The version is copied from transaction offset 48. -/
theorem versionSite {tx : Word} (h : Point sp m rs g 1436#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (body : g 21 = tx)
    (read : DataAccess p.readable (tx + 48#64) 4) :
    CheckedArrives p t (fun u => Call .write sp g
      (storeLE 4 t.mem (sp + 124#64) (signed (readLE t.mem (tx + 48#64) 4)))
      (sp + ctxAt) 1452#64 u ∧ u.regs 11 = sp + 124#64 ∧ u.regs 12 = 4#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r21 : r 21 = tx := (kept 21 (by decide)).trans body
  rv_window code ex
  simp only [r21]
  refine ⟨read, ?_⟩
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

/-- The outpoint hash is passed from its local slot. -/
theorem prevoutsSite (h : Point sp m rs g 1452#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (at_ : g 20 = sp + 176#64) :
    CheckedArrives p t (fun u => Call .write sp g t.mem (sp + ctxAt) 1464#64 u ∧
      u.regs 11 = sp + 176#64 ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r20 : r 20 = sp + 176#64 := (kept 20 (by decide)).trans at_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, r20, rfl⟩

/-- The sequence hash is passed from its local slot. -/
theorem sequencesSite (h : Point sp m rs g 1464#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (at_ : g 23 = sp + 208#64) :
    CheckedArrives p t (fun u => Call .write sp g t.mem (sp + ctxAt) 1476#64 u ∧
      u.regs 11 = sp + 208#64 ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r23 : r 23 = sp + 208#64 := (kept 23 (by decide)).trans at_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, r23, rfl⟩

/-- The registers after the input record has been located. -/
def located (g : Nat → Word) (dist row : Word) : Nat → Word := put (put g 9 dist) 20 row

/-- The input record address is computed from the index in S1. The
outpoint hash at its start is passed in place. -/
theorem outpointSite {tx row : Word} {i : Nat} (h : Point sp m rs g 1476#64 t)
    (env : Env p sp t.mem) (ctx : g 18 = sp + ctxAt) (body : g 21 = tx) (idx : g 9 = word i)
    (first : readLE t.mem tx 8 + word (104 * i) = row) (read : DataAccess p.readable tx 8) :
    CheckedArrives p t (fun u =>
      Call .write sp (located g (word (104 * i)) row) t.mem (sp + ctxAt) 1502#64 u ∧
        u.regs 11 = row ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r21 : r 21 = tx := (kept 21 (by decide)).trans body
  have r9 : r 9 = word i := (kept 9 (by decide)).trans idx
  replace first : readLE mem tx 8 + word (104 * i) = row := first
  have scale : word i * 104 = word (104 * i) := by
    rw [word, word, BitVec.ofNat_mul, BitVec.mul_comm]
    rfl
  rv_window code ex
  simp only [r21, r9, scale, first]
  exact ⟨read, _, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

/-- The output number is copied from record offset 32. -/
theorem voutSite {row : Word} (h : Point sp m rs g 1502#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (body : g 20 = row)
    (read : DataAccess p.readable (row + 32#64) 4) :
    CheckedArrives p t (fun u => Call .write sp g
      (storeLE 4 t.mem (sp + 132#64) (signed (readLE t.mem (row + 32#64) 4)))
      (sp + ctxAt) 1518#64 u ∧ u.regs 11 = sp + 132#64 ∧ u.regs 12 = 4#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r20 : r 20 = row := (kept 20 (by decide)).trans body
  rv_window code ex
  simp only [r20]
  refine ⟨read, ?_⟩
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

/-- The amount is read through S3 and copied to local offset 160. -/
theorem amountSite {amt : Word} (h : Point sp m rs g 1566#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (body : g 19 = amt)
    (read : DataAccess p.readable amt 8) :
    CheckedArrives p t (fun u => Call .write sp g
      (storeLE 8 t.mem (sp + 160#64) (readLE t.mem amt 8))
      (sp + ctxAt) 1582#64 u ∧ u.regs 11 = sp + 160#64 ∧ u.regs 12 = 8#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r19 : r 19 = amt := (kept 19 (by decide)).trans body
  rv_window code ex
  simp only [r19]
  refine ⟨read, ?_⟩
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

/-- The input sequence is copied from record offset 72. -/
theorem nSequenceSite {tx dist row : Word} (h : Point sp m rs g 1582#64 t)
    (env : Env p sp t.mem) (ctx : g 18 = sp + ctxAt) (body : g 21 = tx) (off : g 9 = dist)
    (first : readLE t.mem tx 8 + dist = row) (header : DataAccess p.readable tx 8)
    (read : DataAccess p.readable (row + 72#64) 4) :
    CheckedArrives p t (fun u => Call .write sp g
      (storeLE 4 t.mem (sp + 120#64) (signed (readLE t.mem (row + 72#64) 4)))
      (sp + ctxAt) 1602#64 u ∧ u.regs 11 = sp + 120#64 ∧ u.regs 12 = 4#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r21 : r 21 = tx := (kept 21 (by decide)).trans body
  have r9 : r 9 = dist := (kept 9 (by decide)).trans off
  replace first : readLE mem tx 8 + dist = row := first
  rv_window code ex
  simp only [r21, r9]
  have at_ : readLE mem tx 8 + (dist + 72) = row + 72#64 := by
    rw [← BitVec.add_assoc, first]
    rfl
  rw [at_]
  refine ⟨header, read, ?_⟩
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

/-- The output hash is passed from its local slot. -/
theorem outputsSite (h : Point sp m rs g 1602#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (at_ : g 22 = sp + 240#64) :
    CheckedArrives p t (fun u => Call .write sp g t.mem (sp + ctxAt) 1614#64 u ∧
      u.regs 11 = sp + 240#64 ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r22 : r 22 = sp + 240#64 := (kept 22 (by decide)).trans at_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, r22, rfl⟩

/-- The lock time is copied from transaction offset 52. -/
theorem lockTimeSite {tx : Word} (h : Point sp m rs g 1614#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (body : g 21 = tx)
    (read : DataAccess p.readable (tx + 52#64) 4) :
    CheckedArrives p t (fun u => Call .write sp g
      (storeLE 4 t.mem (sp + 116#64) (signed (readLE t.mem (tx + 52#64) 4)))
      (sp + ctxAt) 1630#64 u ∧ u.regs 11 = sp + 116#64 ∧ u.regs 12 = 4#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r21 : r 21 = tx := (kept 21 (by decide)).trans body
  rv_window code ex
  simp only [r21]
  refine ⟨read, ?_⟩
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

/-- The full hash type is copied from its saved argument. -/
theorem hashTypeSite (h : Point sp m rs g 1630#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call .write sp g
      (storeLE 4 t.mem (sp + 112#64) (readLE t.mem (sp + 48#64) 8))
      (sp + ctxAt) 1644#64 u ∧ u.regs 11 = sp + 112#64 ∧ u.regs 12 = 4#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  rv_window code ex
  simp only [top]
  refine ⟨env.get (by decide), ?_⟩
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
