import BtcLean.Impl.ISA.X86.WitnessHashOperands
import BtcLean.Impl.ISA.X86.WitnessHashFields

/-!
  # The first BIP143 block of x86-64 SignatureHash

  For a version-zero signature SignatureHash saves the amount pointer,
  clears all three hashes and splits the hash type into two fields. The
  mask 0x80 selects ANYONECANPAY and 0x1e is two exactly for NONE and
  SINGLE.

  Checked claims:
  * All three local hashes are zero when the cache pointer is tested.
  * The block writes nothing else.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State}

/-- The three hashes start 176 bytes above the stack pointer. -/
def hashes : Word × Nat := (176#64, 96)

/-- Storing one hash changes only the block of all three. -/
theorem hash_changes (m : Memory) (sp o w0 w1 w2 w3 : Word)
    (fits : (o - 176#64).toNat + 32 ≤ 96) :
    Changes (spots sp [hashes]) m (put32 m (sp + o) w0 w1 w2 w3) := by
  intro x gap
  refine put32_changes m (sp + o) w0 w1 w2 w3 x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have outside := gap (sp + 176#64, 96) (by simp [spots, hashes])
  have apart : DisjointRead (sp + 176#64) 96 x 1 := by
    intro i lt
    obtain rfl : i = 0 := by omega
    simpa using outside
  have := apart.storeField (o - 176#64).toNat 32 fits 0 (by decide)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm 176#64,
    BitVec.sub_add_cancel] at this
  simpa using this

/-- Storing one hash preserves the bytes of another. -/
theorem hash_other (m : Memory) (sp o q w0 w1 w2 w3 : Word)
    (gap : ∀ i : Fin 32, 32 ≤ (q + BitVec.ofNat 64 i.val - o).toNat) :
    ShaReply.argument (put32 m (sp + o) w0 w1 w2 w3) (sp + q) 32#64 =
      ShaReply.argument m (sp + q) 32#64 :=
  (put32_changes m (sp + o) w0 w1 w2 w3).argument
    (Clear.single (DisjointRead.atOffsets sp gap))

/-- All three hashes after they are cleared. -/
def blank (m : Memory) (sp : Word) : Memory :=
  put32 (put32 (put32 m (sp + 176#64) 0 0 0 0) (sp + 208#64) 0 0 0 0) (sp + 240#64) 0 0 0 0

/-- Two aligned stores of a cleared vector register. -/
private def zero16 (m : Memory) (sp o : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + o) 0) (sp + (o + 8#64)) 0

/-- The routine stays mapped after a store in the hash block. -/
theorem hash_code (env : Env p sp m) (o : Word) (fit : (o - 176#64).toNat + 8 ≤ 96)
    {heap : Memory} (c : Mapped here coreAMD64SignatureHash heap) (v : Word) :
    Mapped here coreAMD64SignatureHash (storeLE 8 heap (sp + o) v) := by
  refine c.afterStore 8 v ?_
  have := (codeAway (env.store 176#64 96 (by decide)) env.text.2).storeField
    (o - 176#64).toNat 8 fit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm 176#64,
    BitVec.sub_add_cancel] at this

/-- Repeated 32-bit moves do not change a 32-bit mask. -/
private theorem masked (x k : Word) :
    resize false (resize false (resize false x &&& k)) = resize false (resize false x &&& k) := by
  simp [resize]

private theorem moved (x k : Word) :
    resize false (resize false (resize false x) &&& k) = resize false (resize false x &&& k) := by
  simp [resize]

/-- The live values once the hash type has been split into its masks. -/
structure Masked (t u : State) (sp : Word) : Prop where
  /-- RBX still holds the script. -/
  script : u.regs 3 = t.regs 3
  /-- R13 has the amount pointer from R9. -/
  amount : u.regs 13 = t.regs 9
  /-- R14 still holds the input index. -/
  index : u.regs 14 = t.regs 14
  /-- R15 still holds the transaction. -/
  tx : u.regs 15 = t.regs 15
  /-- RDX still holds the cache pointer. -/
  cache : u.regs 2 = t.regs 2
  /-- EAX is zero exactly without ANYONECANPAY. -/
  anyone : u.regs 0 = resize false (resize false (readLE t.mem (sp + 44#64) 4) &&& 128#64)
  /-- R12D is two exactly for NONE and SINGLE. -/
  partly : u.regs 12 = resize false (resize false (readLE t.mem (sp + 44#64) 4) &&& 30#64)

/-- The first three stores and both masks, up to +1344. -/
private theorem clearFirst (h : Point sp fs m rs g 1296#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => u.pc = here + 1344#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      Masked t u sp ∧ u.regs 16 = 0 ∧ u.regs 17 = 0 ∧
      u.mem = zero16 (zero16 (zero16 t.mem sp 176#64) sp 192#64) sp 208#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have at_ := fun o fit {heap} => hash_code (heap := heap) env o fit
  x86_block code
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.load 44#64 4 (by decide), env.store 176#64 16 (by decide),
    env.vector 176#64 (by decide), ?_⟩
  have c0 := at_ 184#64 (by decide) (at_ 176#64 (by decide) code 0) 0
  x86_block c0
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 192#64 16 (by decide), env.vector 192#64 (by decide), ?_⟩
  have c1 := at_ 200#64 (by decide) (at_ 192#64 (by decide) c0 0) 0
  x86_block c1
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 208#64 16 (by decide), env.vector 208#64 (by decide), ?_⟩
  have c2 := at_ 216#64 (by decide) (at_ 208#64 (by decide) c1 0) 0
  x86_block c2 1344
  simp only [BitVec.reduceAdd]
  exact ⟨(by decide : (here + 1344#64).toNat < 2 ^ 47), _, .refl, rfl, top, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, moved _ _, masked _ _⟩, rfl, rfl, rfl⟩

/-- The last three stores and the test of the cache pointer. -/
private theorem clearLast (pc : t.pc = here + 1344#64) (top : t.regs 4 = sp)
    (env : Env p sp t.mem) (lo : t.regs 16 = 0) (hi : t.regs 17 = 0) (cache : t.regs 2 ≠ 0) :
    CheckedArrives p t (fun u => u.pc = here + 1377#64 ∧ u.fsBase = t.fsBase ∧
      u.regs = t.regs ∧
      u.mem = zero16 (zero16 (zero16 t.mem sp 224#64) sp 240#64) sp 256#64) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 1344#64 := pc
  replace top : r 4 = sp := top
  replace lo : r 16 = 0 := lo
  replace hi : r 17 = 0 := hi
  have some : (r 2 == 0) = false := beq_eq_false_iff_ne.mpr cache
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have at_ := fun o fit {heap} => hash_code (heap := heap) env o fit
  x86_block code
  simp only [top, lo, hi, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 224#64 16 (by decide), env.vector 224#64 (by decide), ?_⟩
  have c3 := at_ 232#64 (by decide) (at_ 224#64 (by decide) code 0) 0
  x86_block c3
  simp only [top, lo, hi, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 240#64 16 (by decide), env.vector 240#64 (by decide), ?_⟩
  have c4 := at_ 248#64 (by decide) (at_ 240#64 (by decide) c3 0) 0
  x86_block c4
  simp only [top, lo, hi, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 256#64 16 (by decide), env.vector 256#64 (by decide), ?_⟩
  have c5 := at_ 264#64 (by decide) (at_ 256#64 (by decide) c4 0) 0
  x86_block c5
  simp only [some, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
  exact ⟨(by decide : (here + 1377#64).toNat < 2 ^ 47), _, .refl, rfl, rfl, rfl, rfl⟩

/-- The block from +1296 to +1377, for a call with a cache pointer. -/
theorem clearSite (h : Point sp fs m rs g 1296#64 t) (env : Env p sp t.mem)
    (cache : t.regs 2 ≠ 0) :
    CheckedArrives p t (fun u => u.pc = here + 1377#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      Masked t u sp ∧ u.mem = blank t.mem sp) := by
  obtain ⟨user, u, path, pc, top, tls, live, lo, hi, mem⟩ := clearFirst h env
  obtain ⟨_, v, path', pc', tls', regs, mem'⟩ :=
    clearLast pc top (env.trace path) lo hi (live.cache ▸ cache)
  refine ⟨user, v, path.trans path', pc', regs ▸ top, tls'.trans tls,
    ⟨regs ▸ live.script, regs ▸ live.amount, regs ▸ live.index, regs ▸ live.tx,
      regs ▸ live.cache, regs ▸ live.anyone, regs ▸ live.partly⟩, ?_⟩
  rw [mem', mem]
  simp only [blank, put32, zero16, BitVec.add_assoc, BitVec.reduceAdd]

/-- Clearing gives all three zero hashes and changes only their block. -/
theorem blank_spec (m : Memory) (sp : Word) :
    Changes (spots sp [hashes]) m (blank m sp) ∧
    ShaReply.argument (blank m sp) (sp + 176#64) 32#64 = Script.Sighash.zeroHash ∧
    ShaReply.argument (blank m sp) (sp + 208#64) 32#64 = Script.Sighash.zeroHash ∧
    ShaReply.argument (blank m sp) (sp + 240#64) 32#64 = Script.Sighash.zeroHash := by
  refine ⟨?_, ?_, ?_, put32_zero⟩
  · refine ((hash_changes _ sp 176#64 0 0 0 0 (by decide)).trans
      (hash_changes _ sp 208#64 0 0 0 0 (by decide))).trans
      (hash_changes _ sp 240#64 0 0 0 0 (by decide))
  · rw [blank, hash_other _ sp 240#64 176#64 _ _ _ _ (by decide),
      hash_other _ sp 208#64 176#64 _ _ _ _ (by decide), put32_zero]
  · rw [blank, hash_other _ sp 240#64 208#64 _ _ _ _ (by decide), put32_zero]

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
