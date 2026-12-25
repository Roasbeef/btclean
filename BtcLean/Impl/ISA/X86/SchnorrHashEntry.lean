import BtcLean.Impl.ISA.X86.SchnorrHashFrame
import BtcLean.Impl.ISA.X86.EvalLegacyCount

/-!
  # The entry tests of x86-64 SignatureHashSchnorr

  The prologue is followed by the choice between key path and tapscript,
  the check of the input index and the two flags of the precomputed data.

  Checked claims:
  * With valid arguments the path from the entry reaches the first hash
    block with the arguments in their registers.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Hasher
open Eval.LegacyHash (inputCount)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs tx exec cache : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {i n : Nat} {leaf : Bool}

/-- The input count and both flags of the precomputed data are checked. -/
theorem tests (env : Env routine p sp m) (body : r 3 = tx) (index : resize false (r 1) = word i)
    (data : r 14 = cache) (first : UserSpan p.readable tx 8)
    (last : UserSpan p.readable (tx + 8#64) 8)
    (gap : (readLE m (tx + 8#64) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n)
    (one : UserSpan p.readable (cache + 160#64) 1) (ready : readLE m (cache + 160#64) 1 = 1)
    (two : UserSpan p.readable (cache + 288#64) 1) (spent : readLE m (cache + 288#64) 1 = 1) :
    CheckedArrives p ⟨here + 98#64, r, f, m, fs⟩ (fun t => t.pc = here + 224#64 ∧ t.mem = m ∧
      t.fsBase = fs ∧ t.regs 13 = word i ∧ ∀ j ∈ [1, 3, 4, 5, 11, 12, 14, 15], t.regs j = r j) := by
  have code : Mapped here coreAMD64SignatureHashSchnorr m := env.text.1
  have ex := env.text.2
  have yes : (word i).toNat < (word n).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  replace index : BitVec.zeroExtend 64 (BitVec.truncate 32 (r 1)) = word i := index
  replace gap : (readLE m (tx + 8) 8).toNat = (readLE m tx 8).toNat + 104 * n := gap
  replace ready : readLE m (cache + 160) 1 = 1 := ready
  replace spent : readLE m (cache + 288) 1 = 1 := spent
  x86_block code
  simp only [body, zeroAdd, addZero, index]
  refine ⟨last, first, ?_⟩
  rw [inputCount gap small, decide_eq_true yes]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
  x86_block code
  simp only [data, ready, zeroAdd]
  refine ⟨one, ?_⟩
  change CheckedArrives p ⟨here + 145#64, _, _, _, _⟩ _
  x86_block code
  simp only [data, spent, zeroAdd]
  refine ⟨two, ?_⟩
  change CheckedArrives p ⟨here + 224#64, _, _, _, _⟩ _
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { decide := true }) only [List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, put_apply, ↓reduceIte, and_self]

/-- The signature version selects key path or tapscript. -/
theorem branch (code : Mapped here coreAMD64SignatureHashSchnorr m)
    (ex : UserSpan p.executable here coreAMD64SignatureHashSchnorr.size)
    (version : (r 9).truncate 32 = if leaf then 3#32 else 2#32) :
    CheckedArrives p ⟨here + (if leaf then 82#64 else 840#64), r, f, m, fs⟩ (fun t =>
      t.pc = here + 98#64 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 11 = (if leaf then 1 else 0) ∧
      ∀ j ∈ [1, 3, 4, 5, 12, 14, 15], t.regs j = r j) := by
  cases leaf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    x86_block code
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
    simp (config := { decide := true }) only [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, put_apply, ↓reduceIte, and_self]
  · have three : (BitVec.zeroExtend 64 (BitVec.truncate 32 (r 9)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 (3 : Word))) = true := by
      rw [version]
      decide
    simp only [↓reduceIte]
    x86_block code
    rw [three]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
    x86_block code 98
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
    simp (config := { decide := true }) only [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, put_apply, ↓reduceIte, and_self]

/-- The path from the entry to the first hash block. -/
theorem enter (env : Env routine p sp m) (top : r 4 = sp + 424#64)
    (stack : UserSpan p.readable (sp + 432#64) 12) (tls : Foreign routine p sp (fs + 40#64) 8)
    (prepared : readLE m (sp + 432#64) 8 = cache)
    (version : (r 9).truncate 32 = if leaf then 3#32 else 2#32) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => t.pc = here + 98#64 ∧
      t.regs 4 = sp ∧
      t.fsBase = fs ∧ t.mem = framed m sp (readLE m (fs + 40#64) 8) r ∧ t.regs 3 = r 2 ∧
      t.regs 5 = resize false (r 9) ∧ t.regs 11 = (if leaf then 1 else 0) ∧
      t.regs 12 = r 6 ∧ t.regs 14 = cache ∧
      t.regs 15 = resize false (r 8) ∧ t.regs 1 = r 1) := by
  have code : Mapped here coreAMD64SignatureHashSchnorr m := env.text.1
  have ex := env.text.2
  have one : UserSpan p.readable (sp + 432#64) 8 := by simpa using stack.field 0 8 (by decide)
  have two : UserSpan p.readable (sp + 440#64) 4 := by
    have := stack.field 8 4 (by decide)
    rwa [BitVec.add_assoc] at this
  have skip (o v : Word) (heap : Memory) (fit : Within routine [(o, 8)]) :
      readLE (storeLE 8 heap (sp + o) v) (fs + 40) 8 = readLE heap (fs + 40) 8 :=
    (tls.2.clear fit (sp + o, 8) (by simp [StackBlock.spots])).read_store _ _
  x86_block code
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  simp only [zeroAdd]
  simp (disch := decide) only [skip, DisjointRead.read_field]
  refine ⟨one, two, tls.1, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  have two_ : (BitVec.zeroExtend 64 (BitVec.truncate 32 (r 9)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 (2 : Word))) = !leaf := by
    rw [version]
    cases leaf <;> decide
  rw [two_]
  change CheckedArrives p ⟨_, _, _, framed m sp (readLE m (fs + 40#64) 8) r, fs⟩ _
  replace code : Mapped here coreAMD64SignatureHashSchnorr
    (framed m sp (readLE m (fs + 40#64) 8) r) := code
  have pcs : (if (!leaf) = true then here + (70#64 + (2#64 + (4#64 + (6#64 + BitVec.ofInt 64 758))))
      else here + (70#64 + (2#64 + (4#64 + 6#64)))) = here + if leaf then 82#64 else 840#64 := by
    cases leaf <;> rfl
  rw [pcs]
  refine ArrivesWith.mono (mode := some p) (branch (leaf := leaf) code ex version)
    fun t h => ?_
  obtain ⟨pc, mem, tls, a11, rest⟩ := h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at rest
  obtain ⟨a1, a3, a4, a5, a12, a14, a15⟩ := rest
  exact ⟨pc, a4, tls, mem, a3, a5, a11, a12, a14.trans prepared, a15, a1⟩

end BtcLean.Impl.ISA.X86.SchnorrHash
