import BtcLean.Impl.ISA.X86.WitnessHashClear

/-!
  # Choosing the three hashes in x86-64 SignatureHash

  With a prepared cache the routine copies the cached hashes that the
  hash type calls for and leaves the others zero. SINGLE leaves the
  output hash to a separate block when its output exists.

  Checked claims:
  * The two masks and the base type agree with the Lean flag tests for
    every 32-bit hash type.
  * Each block copies one 32-byte hash and keeps the other two.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State}

/-- The hash type as a 32-bit load leaves it in a register. -/
def typeWord (x : UInt32) : Word := x.toBitVec.zeroExtend 64

private theorem bits (x : UInt32) (k : UInt32) (n : UInt32) :
    (x &&& k == n) = (x.toBitVec &&& k.toBitVec == n.toBitVec) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← UInt32.toBitVec_inj]
  simp

/-- The mask 0x80 selects ANYONECANPAY. -/
theorem anyone_word (x : UInt32) :
    (resize false (typeWord x &&& 128#64) == 0) = !anyoneCanPay x := by
  have h := bits x 0x80 0
  rw [anyoneCanPay, bne, Bool.not_not, h]
  change _ = (x.toBitVec &&& 128#32 == 0#32)
  simp only [typeWord, resize, Bool.false_eq_true, ↓reduceIte]
  generalize x.toBitVec = y
  bv_decide

/-- The mask 0x1e gives two exactly for NONE and SINGLE. -/
theorem partial_word (x : UInt32) :
    (resize false (typeWord x &&& 30#64) == 2) = (isSingle x || isNone x) := by
  rw [isSingle, isNone, baseType, bits x 0x1f 3, bits x 0x1f 2]
  change _ = ((x.toBitVec &&& 31#32 == 3#32) || (x.toBitVec &&& 31#32 == 2#32))
  simp only [typeWord, resize, Bool.false_eq_true, ↓reduceIte]
  generalize x.toBitVec = y
  bv_decide

/-- The five-bit base type is three exactly for SINGLE. -/
theorem single_word (x : UInt32) :
    (resize false (typeWord x &&& 31#64) == 3) = isSingle x := by
  rw [isSingle, baseType, bits x 0x1f 3]
  change _ = (x.toBitVec &&& 31#32 == 3#32)
  simp only [typeWord, resize, Bool.false_eq_true, ↓reduceIte]
  generalize x.toBitVec = y
  bv_decide

/-- The loaded hash type is its zero extension. -/
theorem type_load {x : UInt32} {w : Word} (h : w.truncate 32 = x.toBitVec) :
    resize false w = typeWord x := by
  simp only [resize, Bool.false_eq_true, ↓reduceIte, h, typeWord]

/-- The comparison of the base type less two with one keeps NONE and SINGLE. -/
theorem range_word (x : UInt32) :
    (decide ((resize false (resize false (resize false (typeWord x &&& 31#64) + -2))).toNat <
      (resize false 1).toNat) ||
      resize false (resize false (resize false (typeWord x &&& 31#64) + -2)) == resize false 1) =
      (isSingle x || isNone x) := by
  rw [isSingle, isNone, baseType, bits x 0x1f 3, bits x 0x1f 2]
  change _ = ((x.toBitVec &&& 31#32 == 3#32) || (x.toBitVec &&& 31#32 == 2#32))
  have lt (a b : Word) : decide (a.toNat < b.toNat) = a.ult b := rfl
  simp only [typeWord, resize, Bool.false_eq_true, ↓reduceIte, lt]
  generalize x.toBitVec = y
  bv_decide

/-- The registers that stay live through the selection. -/
def live : List Nat := [2, 3, 4, 12, 13, 14, 15]

/-- Checking the live registers one at a time. -/
theorem live_all {P : Nat → Prop} :
    (∀ j ∈ live, P j) ↔ P 2 ∧ P 3 ∧ P 4 ∧ P 12 ∧ P 13 ∧ P 14 ∧ P 15 := by
  simp [live]

/-- A caller hash copied into a local slot. -/
def fetch (m : Memory) (a b : Word) : Memory :=
  put32 m a (readLE m b 8) (readLE m (b + 8#64) 8) (readLE m (b + 16#64) 8)
    (readLE m (b + 24#64) 8)

/-- A repeated 32-bit move has no further effect. -/
theorem twice (y : Word) : BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 y))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 y) := by
  simp

/-- A store in the frame preserves a word of a caller range. -/
theorem Away.word {a b : Word} {n : Nat} (away : Away sp a n) (q : Nat) (fit : q + 8 ≤ n)
    (place : a + BitVec.ofNat 64 q = b) (heap : Memory) (o v : Word)
    (within : (o - below.1).toNat + 8 ≤ 4896) :
    readLE (storeLE 8 heap (sp + o) v) b 8 = readLE heap b 8 := by
  subst place
  have clear := (away.clear (os := [(o, 8)]) (by
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    exact within)).field q 8 fit
  exact (clear (sp + o, 8) (by simp [spots])).read_store _ _

/-- The outputs block copies the cached output hash. -/
theorem outputsCopy {cache : Word} (pc : t.pc = here + 1461#64) (top : t.regs 4 = sp)
    (env : Env p sp t.mem) (rdx : t.regs 2 = cache)
    (read : UserSpan p.readable (cache + 225#64) 32) :
    CheckedArrives p t (fun u => u.pc = here + 1493#64 ∧ u.fsBase = t.fsBase ∧
      (∀ j ∈ live, u.regs j = t.regs j) ∧
      u.mem = fetch t.mem (sp + 240#64) (cache + 225#64)) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 1461#64 := pc
  replace top : r 4 = sp := top
  replace rdx : r 2 = cache := rdx
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have at_ := fun o fit {heap} => hash_code (heap := heap) env o fit
  have r1 : UserSpan p.readable (cache + 225#64) 16 := by simpa using read.field 0 16 (by decide)
  have r2 : UserSpan p.readable (cache + 241#64) 16 := by
    have := read.field 16 16 (by decide)
    rwa [BitVec.add_assoc] at this
  x86_block code
  simp only [top, rdx, zeroAdd, BitVec.reduceAdd]
  refine ⟨r1, r2, env.store 240#64 16 (by decide), env.vector 240#64 (by decide), ?_⟩
  have c0 := at_ 248#64 (by decide) (at_ 240#64 (by decide) code (readLE mem (cache + 225#64) 8))
    (readLE mem (cache + 233#64) 8)
  x86_block c0 1493
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 256#64 16 (by decide), env.vector 256#64 (by decide),
    (by decide : (here + 1493#64).toNat < 2 ^ 47), _, .refl, rfl, rfl,
    live_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  simp only [fetch, put32, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

/-- The sequences block copies the cached sequence hash and goes on to
the outputs for a base type other than NONE and SINGLE. -/
theorem sequencesCopy {cache : Word} (pc : t.pc = here + 2737#64) (top : t.regs 4 = sp)
    (env : Env p sp t.mem) (rdx : t.regs 2 = cache) (all : (resize false (t.regs 12) == 2) = false)
    (read : UserSpan p.readable (cache + 193#64) 32) :
    CheckedArrives p t (fun u => u.pc = here + 1461#64 ∧ u.fsBase = t.fsBase ∧
      (∀ j ∈ live, u.regs j = t.regs j) ∧
      u.mem = fetch t.mem (sp + 208#64) (cache + 193#64)) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 2737#64 := pc
  replace top : r 4 = sp := top
  replace rdx : r 2 = cache := rdx
  replace all : (resize false (r 12) == resize false 2) = false := all
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at all
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have at_ := fun o fit {heap} => hash_code (heap := heap) env o fit
  have r1 : UserSpan p.readable (cache + 193#64) 16 := by simpa using read.field 0 16 (by decide)
  have r2 : UserSpan p.readable (cache + 209#64) 16 := by
    have := read.field 16 16 (by decide)
    rwa [BitVec.add_assoc] at this
  x86_block code
  simp only [top, rdx, zeroAdd, BitVec.reduceAdd]
  refine ⟨r1, r2, env.store 208#64 16 (by decide), env.vector 208#64 (by decide), ?_⟩
  have c0 := at_ 216#64 (by decide) (at_ 208#64 (by decide) code (readLE mem (cache + 193#64) 8))
    (readLE mem (cache + 201#64) 8)
  x86_block c0
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 224#64 16 (by decide), env.vector 224#64 (by decide), ?_⟩
  have c1 := at_ 232#64 (by decide) (at_ 224#64 (by decide) c0 (readLE mem (cache + 209#64) 8))
    (readLE mem (cache + 217#64) 8)
  x86_block c1
  simp only [all, Bool.not_false, ↓reduceIte]
  refine ⟨(by decide : (here + 1461#64).toNat < 2 ^ 47), _, .refl, rfl, rfl,
    live_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  simp only [fetch, put32, BitVec.add_assoc, BitVec.reduceAdd]

/-- The ready byte is loaded and ANYONECANPAY takes a separate path. -/
theorem readyTest {cache : Word} {x : UInt32} (pc : t.pc = here + 1377#64) (top : t.regs 4 = sp)
    (env : Env p sp t.mem) (rdx : t.regs 2 = cache)
    (rax : t.regs 0 = resize false (typeWord x &&& 128#64))
    (ready : readLE t.mem (cache + 257#64) 1 = 1)
    (read : UserSpan p.readable (cache + 257#64) 1) :
    CheckedArrives p t (fun u =>
      u.pc = here + (if anyoneCanPay x then 2632#64 else 1392#64) ∧ u.fsBase = t.fsBase ∧
      (∀ j ∈ live, u.regs j = t.regs j) ∧ u.regs 1 = 1 ∧ u.mem = t.mem) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 1377#64 := pc
  replace top : r 4 = sp := top
  replace rdx : r 2 = cache := rdx
  replace ready : readLE mem (cache + 257) 1 = 1 := ready
  replace rax : r 0 = _ := rax
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have test := anyone_word x
  x86_block code
  simp only [rdx, zeroAdd]
  refine ⟨read, ?_⟩
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at rax test
  simp only [ready, rax]
  rw [twice, test]
  cases anyoneCanPay x
  all_goals
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
      live_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The prevouts block copies the cached outpoint hash. NONE and SINGLE
skip the sequence hash. -/
theorem prevoutsCopy {cache : Word} {x : UInt32} (pc : t.pc = here + 1392#64)
    (top : t.regs 4 = sp) (env : Env p sp t.mem) (rdx : t.regs 2 = cache)
    (rcx : t.regs 1 = 1) (kind : (readLE t.mem (sp + 44#64) 4).truncate 32 = x.toBitVec)
    (read : UserSpan p.readable (cache + 161#64) 32) (away : Away sp (cache + 161#64) 32) :
    CheckedArrives p t (fun u =>
      u.pc = here + (if isSingle x || isNone x then 1451#64 else 2737#64) ∧
      u.fsBase = t.fsBase ∧ (∀ j ∈ live, u.regs j = t.regs j) ∧
      u.regs 0 = resize false (typeWord x &&& 31#64) ∧
      u.mem = fetch t.mem (sp + 176#64) (cache + 161#64)) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 1392#64 := pc
  replace top : r 4 = sp := top
  replace rdx : r 2 = cache := rdx
  replace rcx : r 1 = 1 := rcx
  replace kind : resize false (readLE mem (sp + 44) 4) = typeWord x := type_load kind
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have at_ := fun o fit {heap} => hash_code (heap := heap) env o fit
  have r1 : UserSpan p.readable (cache + 161#64) 16 := by simpa using read.field 0 16 (by decide)
  have r2 : UserSpan p.readable (cache + 177#64) 16 := by
    have := read.field 16 16 (by decide)
    rwa [BitVec.add_assoc] at this
  x86_block code
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at kind
  simp only [top, rcx, kind, zeroAdd, BitVec.reduceAdd]
  have set : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 (BitVec.truncate 8 (1 : Word)))) == 0) = false := by decide
  simp only [set, Bool.false_eq_true, ↓reduceIte]
  refine ⟨env.load 44#64 4 (by decide), ?_⟩
  x86_block code
  simp only [top, rdx, zeroAdd, BitVec.reduceAdd]
  refine ⟨r1, env.store 176#64 16 (by decide), env.vector 176#64 (by decide), ?_⟩
  have c0 := at_ 184#64 (by decide) (at_ 176#64 (by decide) code (readLE mem (cache + 161#64) 8))
    (readLE mem (cache + 169#64) 8)
  x86_block c0
  have k1 (heap : Memory) (o v : Word) (w) := away.word (b := cache + 177#64) 16 (by decide)
    (by rw [BitVec.add_assoc]; rfl) heap o v w
  have k2 (heap : Memory) (o v : Word) (w) := away.word (b := cache + 185#64) 24 (by decide)
    (by rw [BitVec.add_assoc]; rfl) heap o v w
  simp only [top, rdx, zeroAdd, BitVec.reduceAdd]
  have e1 : readLE (storeLE 8 (storeLE 8 mem (sp + 176#64) (readLE mem (cache + 161#64) 8))
      (sp + 184#64) (readLE mem (cache + 169#64) 8)) (cache + 177) 8 =
      readLE mem (cache + 177#64) 8 :=
    (k1 _ 184#64 _ (by decide)).trans (k1 _ 176#64 _ (by decide))
  have e2 : readLE (storeLE 8 (storeLE 8 mem (sp + 176#64) (readLE mem (cache + 161#64) 8))
      (sp + 184#64) (readLE mem (cache + 169#64) 8)) (cache + 185#64) 8 =
      readLE mem (cache + 185#64) 8 :=
    (k2 _ 184#64 _ (by decide)).trans (k2 _ 176#64 _ (by decide))
  simp only [e1, e2]
  refine ⟨r2, env.store 192#64 16 (by decide), env.vector 192#64 (by decide), ?_⟩
  have c1 := at_ 200#64 (by decide) (at_ 192#64 (by decide) c0 (readLE mem (cache + 177#64) 8))
    (readLE mem (cache + 185#64) 8)
  x86_block c1
  have test := range_word x
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at test
  have test' := congrArg (! ·) test
  erw [test']
  cases isSingle x || isNone x
  all_goals
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl,
      live_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    simp only [fetch, put32, BitVec.add_assoc, BitVec.reduceAdd]

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
