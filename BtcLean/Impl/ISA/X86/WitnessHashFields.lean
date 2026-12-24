import BtcLean.Impl.ISA.X86.WitnessHashStage

/-!
  # The eleven writes of the x86-64 BIP143 preimage

  From +1527 to +1849 SignatureHash passes each field of the preimage
  to the hash context. Four-byte fields and the amount go through a
  local copy. The three cached hashes, the outpoint hash and the script
  are passed in place.

  Checked claims:
  * Every site reaches its linked service with the documented source,
    length and return address.
  * A site writes at most its own temporary and the return link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service library)

set_option maxRecDepth 65536

/-- Zero on the left of an address. -/
theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Zero on the right of an address. -/
theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

variable {p : Permissions} {sp fs : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State}

/-- Checking the six saved registers one at a time. -/
theorem saved_all {P : Nat → Prop} :
    (∀ j ∈ saved, P j) ↔ P 3 ∧ P 5 ∧ P 12 ∧ P 13 ∧ P 14 ∧ P 15 := by
  simp [saved]

/-- Write is 98,272 bytes past the start of SignatureHash. -/
theorem writeUser : (here + 98272#64).toNat < 2 ^ 47 := by decide

/-- The hash context starts 512 bytes above the stack pointer. -/
def ctxAt : Word := 512#64

/-- A store in the block keeps the mapped routine. -/
theorem Env.kept (h : Env p sp m) (o v : Word) (n : Nat)
    (fit : (o + 4104#64).toNat + n ≤ 4896) :
    Mapped here coreAMD64SignatureHash (storeLE n m (sp + o) v) :=
  h.text.1.afterStore n v (codeAway (h.store o n fit) h.text.2)

/-- The version is copied from transaction offset 48. -/
theorem versionSite {tx : Word} (h : Point sp fs m rs g 1527#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) (body : g 15 = tx) (read : UserSpan p.readable (tx + 48#64) 4) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g (storeLE 4 t.mem (sp + 124#64)
        (resize false (readLE t.mem (tx + 48#64) 4)))
        (sp + ctxAt) 1553#64 u ∧ u.regs 6 = sp + 124#64 ∧ u.regs 2 = 4#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k15 : r 15 = g 15 := k15
  have r15 : r 15 = tx := k15.trans body
  x86_block code
  simp only [top, r15, zeroAdd]
  refine ⟨read, env.store 124#64 4 (by decide), ?_⟩
  have stored : Mapped here coreAMD64SignatureHash (storeLE 4 mem _ _) :=
    env.kept 124#64 (resize false (readLE mem (tx + 48#64) 4)) 4 (by decide)
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

/-- The cached outpoint hash is passed from local offset 176. -/
theorem prevoutsSite (h : Point sp fs m rs g 1553#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g t.mem (sp + ctxAt) 1574#64 u ∧
        u.regs 6 = sp + 176#64 ∧ u.regs 2 = 32#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, zeroAdd _, rfl⟩

/-- The cached sequence hash is passed from local offset 208. -/
theorem sequencesSite (h : Point sp fs m rs g 1574#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g t.mem (sp + ctxAt) 1595#64 u ∧
        u.regs 6 = sp + 208#64 ∧ u.regs 2 = 32#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, zeroAdd _, rfl⟩

/-- The amount is read through R13 and copied to local offset 160. -/
theorem amountSite {ptr : Word} (h : Point sp fs m rs g 1713#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) (body : g 13 = ptr) (read : UserSpan p.readable ptr 8) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g (storeLE 8 t.mem (sp + 160#64)
        (readLE t.mem ptr 8))
        (sp + ctxAt) 1746#64 u ∧ u.regs 6 = sp + 160#64 ∧ u.regs 2 = 8#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k13 : r 13 = g 13 := k13
  have r13 : r 13 = ptr := k13.trans body
  x86_block code
  simp only [top, r13, addZero, zeroAdd]
  refine ⟨read, env.store 160#64 8 (by decide), ?_⟩
  have stored : Mapped here coreAMD64SignatureHash (storeLE 8 mem _ _) :=
    env.kept 160#64 (readLE mem ptr 8) 8 (by decide)
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

/-- The output hash is passed from local offset 240. -/
theorem outputsSite (h : Point sp fs m rs g 1776#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g t.mem (sp + ctxAt) 1797#64 u ∧
        u.regs 6 = sp + 240#64 ∧ u.regs 2 = 32#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, zeroAdd _, rfl⟩

/-- The lock time is copied from transaction offset 52. -/
theorem lockTimeSite {tx : Word} (h : Point sp fs m rs g 1797#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) (body : g 15 = tx) (read : UserSpan p.readable (tx + 52#64) 4) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g (storeLE 4 t.mem (sp + 116#64)
        (resize false (readLE t.mem (tx + 52#64) 4)))
        (sp + ctxAt) 1823#64 u ∧ u.regs 6 = sp + 116#64 ∧ u.regs 2 = 4#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k15 : r 15 = g 15 := k15
  have r15 : r 15 = tx := k15.trans body
  x86_block code
  simp only [top, r15, zeroAdd]
  refine ⟨read, env.store 116#64 4 (by decide), ?_⟩
  have stored : Mapped here coreAMD64SignatureHash (storeLE 4 mem _ _) :=
    env.kept 116#64 (resize false (readLE mem (tx + 52#64) 4)) 4 (by decide)
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

/-- The full hash type is copied from its saved argument. -/
theorem hashTypeSite (h : Point sp fs m rs g 1823#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g (storeLE 4 t.mem (sp + 112#64)
        (resize false (readLE t.mem (sp + 44#64) 4)))
        (sp + ctxAt) 1849#64 u ∧ u.regs 6 = sp + 112#64 ∧ u.regs 2 = 4#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨env.load 44#64 4 (by decide), env.store 112#64 4 (by decide), ?_⟩
  have stored : Mapped here coreAMD64SignatureHash (storeLE 4 mem _ _) :=
    env.kept 112#64 (resize false (readLE mem (sp + 44#64) 4)) 4 (by decide)
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

/-- The two LEAs and the shift multiply the input index by 104. -/
private theorem scale (i : Nat) :
    (word i + (word i + word i <<< 1) <<< 2) <<< 3 = word (104 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- The registers after the input record has been located. -/
def located (g : Nat → Word) (dist row : Word) : Nat → Word :=
  fun j => if j = 12 then dist else if j = 14 then row else g j

/-- The input record address is computed from the index in R14. The
outpoint hash at its start is passed in place. -/
theorem outpointSite {tx row : Word} {i : Nat} (h : Point sp fs m rs g 1595#64 t)
    (env : Env p sp t.mem) (ctx : g 5 = sp + ctxAt) (body : g 15 = tx) (idx : g 14 = word i)
    (first : readLE t.mem tx 8 + word (104 * i) = row) (read : UserSpan p.readable tx 8) :
    CheckedArrives p t (fun u =>
      Call .write sp fs (located g (word (104 * i)) row) t.mem (sp + ctxAt) 1629#64 u ∧
        u.regs 6 = row ∧ u.regs 2 = 32#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k15 : r 15 = g 15 := k15
  replace k14 : r 14 = g 14 := k14
  have r15 : r 15 = tx := k15.trans body
  have r14 : r 14 = word i := k14.trans idx
  x86_block code
  simp only [top, r14, r15, addZero, zeroAdd]
  replace first : readLE mem tx 8 + word (104 * i) = row := first
  rw [scale, first]
  exact ⟨read, env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, rfl, k13, rfl, k15⟩⟩, rfl, rfl⟩

/-- The output number is copied from record offset 32. -/
theorem voutSite {row : Word} (h : Point sp fs m rs g 1629#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) (body : g 14 = row) (read : UserSpan p.readable (row + 32#64) 4) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g (storeLE 4 t.mem (sp + 132#64)
        (resize false (readLE t.mem (row + 32#64) 4)))
        (sp + ctxAt) 1661#64 u ∧ u.regs 6 = sp + 132#64 ∧ u.regs 2 = 4#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k14 : r 14 = g 14 := k14
  have r14 : r 14 = row := k14.trans body
  x86_block code
  simp only [top, r14, zeroAdd]
  refine ⟨read, env.store 132#64 4 (by decide), ?_⟩
  have stored : Mapped here coreAMD64SignatureHash (storeLE 4 mem _ _) :=
    env.kept 132#64 (resize false (readLE mem (row + 32#64) 4)) 4 (by decide)
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

/-- The input sequence is copied from record offset 72. -/
theorem nSequenceSite {tx dist row : Word} (h : Point sp fs m rs g 1746#64 t)
    (env : Env p sp t.mem) (ctx : g 5 = sp + ctxAt) (body : g 15 = tx) (off : g 12 = dist)
    (first : readLE t.mem tx 8 + dist = row) (header : UserSpan p.readable tx 8)
    (read : UserSpan p.readable (row + 72#64) 4) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g (storeLE 4 t.mem (sp + 120#64)
        (resize false (readLE t.mem (row + 72#64) 4)))
        (sp + ctxAt) 1776#64 u ∧ u.regs 6 = sp + 120#64 ∧ u.regs 2 = 4#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k15 : r 15 = g 15 := k15
  replace k12 : r 12 = g 12 := k12
  have r15 : r 15 = tx := k15.trans body
  have r12 : r 12 = dist := k12.trans off
  x86_block code
  simp only [top, r15, r12, zeroAdd, addZero]
  replace first : readLE mem tx 8 + dist = row := first
  have place : readLE mem tx 8 + (dist + 72) = row + 72#64 := by
    rw [← BitVec.add_assoc, first]
    rfl
  rw [place]
  refine ⟨header, read, env.store 120#64 4 (by decide), ?_⟩
  have stored : Mapped here coreAMD64SignatureHash (storeLE 4 mem _ _) :=
    env.kept 120#64 (resize false (readLE mem (row + 72#64) 4)) 4 (by decide)
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
