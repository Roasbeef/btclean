import BtcLean.Impl.ISA.X86.WitnessHashSelect
import BtcLean.Impl.ISA.X86.EvalLegacyCount

/-!
  # The hash type branches of x86-64 SignatureHash

  Four short blocks route the BIP143 path between the copies of the
  cached hashes. The last one compares the input index with the number
  of outputs for SINGLE.

  Checked claims:
  * ANYONECANPAY skips the first two copies for every base type.
  * NONE and SINGLE skip the copy of the output hash.
  * SINGLE hashes one output exactly when the index names one.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash

set_option maxRecDepth 65536

variable {p : Permissions} {sp : Word} {t : State} {x : UInt32}

/-- The masked hash type kept in R12D. -/
def partOf (x : UInt32) : Word := resize false (typeWord x &&& 30#64)

/-- The base type kept in EAX. -/
def baseOf (x : UInt32) : Word := resize false (typeWord x &&& 31#64)

/-- The comparison of R12D with two keeps NONE and SINGLE. -/
theorem part_test (x : UInt32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (partOf x)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 (2 : Word))) = (isSingle x || isNone x) := by
  have h := partial_word x
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at h
  simp only [partOf, resize, Bool.false_eq_true, ↓reduceIte, twice]
  exact h

private theorem base_test (x : UInt32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (baseOf x)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 (3 : Word))) = isSingle x := by
  have h := single_word x
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at h
  simp only [baseOf, resize, Bool.false_eq_true, ↓reduceIte, twice]
  exact h

/-- With ANYONECANPAY the base type alone selects the output hash. -/
theorem anyoneTest (pc : t.pc = here + 2632#64) (env : Env p sp t.mem)
    (part : t.regs 12 = partOf x) (rcx : t.regs 1 = 1) :
    CheckedArrives p t (fun u => 
      u.pc = here + (if isSingle x || isNone x then 2203#64 else 1461#64) ∧ u.fsBase = t.fsBase ∧
      (∀ j ∈ live, u.regs j = t.regs j) ∧ u.mem = t.mem) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 2632#64 := pc
  replace part : r 12 = partOf x := part
  replace rcx : r 1 = 1 := rcx
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [part, part_test]
  cases isSingle x || isNone x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    x86_block code
    have set : (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.signExtend 64 (BitVec.truncate 8 (1 : Word)))) == 0) = false := by decide
    simp only [rcx, set, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
      live_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
      live_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- NONE and SINGLE go from the outpoint hash to the test for SINGLE. -/
theorem partialJump (pc : t.pc = here + 1451#64) (env : Env p sp t.mem)
    (part : t.regs 12 = partOf x) (some : (isSingle x || isNone x) = true) :
    CheckedArrives p t (fun u => 
      u.pc = here + 2210#64 ∧ u.fsBase = t.fsBase ∧ u.regs = t.regs ∧ u.mem = t.mem) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 1451#64 := pc
  replace part : r 12 = partOf x := part
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [part, part_test, some, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The ANYONECANPAY path reloads the base type. -/
theorem baseReload (pc : t.pc = here + 2203#64) (env : Env p sp t.mem)
    (top : t.regs 4 = sp)
    (kind : (readLE t.mem (sp + 44#64) 4).truncate 32 = x.toBitVec) :
    CheckedArrives p t (fun u => 
      u.pc = here + 2210#64 ∧ u.fsBase = t.fsBase ∧ (∀ j ∈ live, u.regs j = t.regs j) ∧
      u.regs 0 = baseOf x ∧ u.mem = t.mem) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 2203#64 := pc
  replace top : r 4 = sp := top
  replace kind : resize false (readLE mem (sp + 44) 4) = typeWord x := type_load kind
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at kind
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code 2210
  simp only [top, kind, zeroAdd]
  exact ⟨env.load 44#64 4 (by decide), by dsimp only; decide, _, .refl, rfl, rfl,
    live_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The registers still live once the cache has been read. -/
def rest : List Nat := [3, 4, 13, 14, 15]

/-- Checking the remaining registers one at a time. -/
theorem rest_all {P : Nat → Prop} :
    (∀ j ∈ rest, P j) ↔ P 3 ∧ P 4 ∧ P 13 ∧ P 14 ∧ P 15 := by
  simp [rest]

/-- SINGLE with a matching output goes to the block that hashes it. All
other cases are done with the output hash. -/
theorem singleTest (pc : t.pc = here + 2210#64) (env : Env p sp t.mem)
    {tx : Word} {i n : Nat} (rax : t.regs 0 = baseOf x) (body : t.regs 15 = tx)
    (index : t.regs 14 = word i) (small : i < 2 ^ 32) (header : UserSpan p.readable tx 40)
    (gap : (readLE t.mem (tx + 32#64) 8).toNat = (readLE t.mem (tx + 24#64) 8).toNat + 40 * n)
    (count : n ≤ 2 ^ 17) :
    CheckedArrives p t (fun u => 
      u.pc = here + (if isSingle x = true ∧ i < n then 2254#64 else 1493#64) ∧
      u.fsBase = t.fsBase ∧ (∀ j ∈ rest, u.regs j = t.regs j) ∧ u.mem = t.mem) := by
  obtain ⟨c, r, f, mem, seg⟩ := t
  obtain rfl : c = here + 2210#64 := pc
  replace rax : r 0 = baseOf x := rax
  replace body : r 15 = tx := body
  replace index : r 14 = word i := index
  replace gap : (readLE mem (tx + 32) 8).toNat = (readLE mem (tx + 24) 8).toNat + 40 * n := gap
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [rax, base_test]
  cases isSingle x
  · simp only [Bool.not_false, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rest_all.mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, true_and, ↓reduceIte]
    x86_block code
    have inv : (-3689348814741910323 : Word) = 14757395258967641293 := by decide
    have fits : (word i).toNat = i ∧ (word n).toNat = n := by
      simp only [word, BitVec.toNat_ofNat]
      omega
    simp only [body, index, zeroAdd, inv, LegacyHash.outputCount gap count, fits]
    refine ⟨header.field 32 8 (by decide), header.field 24 8 (by decide), ?_⟩
    by_cases lt : i < n
    all_goals
      simp only [lt, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rest_all.mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
