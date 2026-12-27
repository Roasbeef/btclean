import BtcLean.Impl.ISA.RV64.Chain.MerkleStore
import BtcLean.Impl.ISA.X86.Chain.MerkleRoot

/-!
  # The results of Core's `ComputeMerkleRoot` on x86-64

  Checked claims:
  * `leads_computeMerkleRoot`: the function stores the root and the flag of `computeMerkleRoot`.
    The vector then holds a live block or none, so that the caller can return it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Level Row Rooted Hashes Spells offsets_ne shown_slice flagSize
  resultRanges rootRanges row_ends words_same spells_copy hashes_keep changes_copy changes_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v b c : Word}
  {n cap size : Nat} {m mid heap : Memory} {r u : Nat → Word} {g : Flags} {xs ys : List Hash256}
  {f : Bool}

set_option maxRecDepth 65536 in
/-- The function stores the flag if the caller asks for it. -/
theorem merkleFlag (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (stage : MerkleStage p H fs v b n cap r m c size ys f u mid) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 368#64, u, g, mid, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 377#64) fs fun q heap => q = u ∧
        InsertSaved p fs r m heap ∧ Changes [(r 2, flagSize (r 2))] mid heap ∧
        Hashes c ys heap ∧ (r 2 ≠ 0#64 → readLE heap (r 2) 1 = if f then 1#64 else 0#64)) := by
  obtain ⟨saved, level, ⟨u4, u5, u12, u14, u15, df⟩⟩ := stage
  have code' := saved.code .computeMerkleRoot
  have ⟨guard, guardFixed, _, _, _⟩ := host
  x_run code' 377
  refine leads_branch (fun null => ?_) fun place => ?_
  · exact reached ⟨rfl, saved, fun _ _ => rfl, level.row.row, fun no => absurd null no⟩
  · obtain ⟨own, taken, one, two, three, four⟩ := site.flag.resolve_left place
    have away := (level.apart taken four).symm.mono_right (.head (k := 32 * ys.length)
      (by have := level.row.fit; omega))
    have row := level.row.row
    clear level
    obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
    x_run code' 377
    refine leads_pause (known := fun heap => Changes [(r 2, 1)] mid heap ∧
      InsertSaved p fs r m heap ∧ readLE heap (r 2) 1 = if f then 1#64 else 0#64)
      ⟨by region, ?_, ?_⟩ ?_
    · constructor <;> x_fact
    · x_fact
      split <;> rfl
    rintro heap ⟨stores, saved, stored⟩
    exact reached ⟨rfl, saved, by rwa [flagSize, ite_eq_right place],
      hashes_keep row stores (by simpa using away), fun _ => stored⟩

set_option maxRecDepth 65536 in
/-- The function stores the root. -/
theorem merkleResult (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (saved : InsertSaved p fs r m mid) (regs : MerkleRegs v f r u)
    (level : Level (user p) H v b n cap (callView r) m c size ys heap) (few : ys.length ≤ 1)
    (hashes : Hashes c ys mid) (u8 : u 8 = c)
    (u13 : u 13 = c + BitVec.ofNat 64 (32 * ys.length)) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 377#64, u, g, mid, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 408#64) fs fun q heap =>
        InsertSaved p fs r m heap ∧ Changes [(r 7, 32)] mid heap ∧
        Spells (r 7) (computeMerkleRoot ys).1.bytes heap ∧ q 4 = u 4 ∧ q 12 = r 7 ∧
        Forward q) := by
  obtain ⟨u4, u5, u12, u14, u15, df⟩ := regs
  have ⟨guard, guardFixed, _, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  have stack := site.stack
  have result := site.result
  have four := site.four
  match ys, few with
  | [], _ =>
    rw [List.length_nil, Nat.mul_zero, BitVec.add_zero] at u13
    x_run code'
    x_run code' 408
    refine leads_pause (known := fun heap => InsertSaved p fs r m heap ∧
      Changes [(r 7, 32)] mid heap ∧ ∀ i < 32, heap (r 7 + word i) = 0#8)
      ⟨?_, by region, ?_⟩ ?_
    · constructor <;> x_fact
    · have none (a : Word) : readLE (fun _ => 0#8) a 8 = 0#64 := by
        simp [readLE]
      refine fun i lt => words_same (heap := fun _ => 0#8) (b := 0#64) ?_ ?_ ?_ ?_ i lt
      all_goals
        rw [none]
        x_fact
    rintro heap ⟨saved, stores, zeros⟩
    refine reached ⟨saved, stores, ?_, by x_fact, by x_fact, by x_fact⟩
    rw [computeMerkleRoot]
    intro i lt
    have small : i < 32 := by rwa [Hash256.bytes, Hash256.length_val] at lt
    have zero : (0 : Hash256).bytes = List.replicate 32 0 := by decide
    simp only [zero, List.getElem_replicate]
    exact zeros i small
  | [x], _ =>
    rw [List.length_singleton] at u13
    have fit := level.row.fit
    rw [List.length_singleton] at fit
    have head : Part (c, 32) (c, 32 * size) := .head (by omega)
    have src : Shown (reads p) 1 (c, 32) := by
      have := shown_slice level.row.own.toShown (o := 0) (k := 32) (by omega)
      rwa [BitVec.add_zero] at this
    have offResult : Apart (r 7, 32) (c, 32) :=
      ((level.apart site.resultTaken site.six).mono head).symm
    have row := hashes 0 (by simp)
    clear level
    x_run code' 383
    refine leads_branch (fun yes => absurd yes.symm (row_ends (n := 1) (by omega) (by omega)))
      fun _ => ?_
    x_run code' 408
    refine leads_pause (known := fun heap => InsertSaved p fs r m heap ∧
      Changes [(r 7, 32)] mid heap ∧ Copy mid heap (r 7) c 32) ⟨?_, by region, ?_⟩ ?_
    · constructor <;> x_fact
    · refine fun i lt => words_same ?_ ?_ ?_ ?_ i lt
      all_goals x_fact
    rintro heap ⟨saved, stores, copied⟩
    refine reached ⟨saved, stores, ?_, by x_fact, by x_fact, by x_fact⟩
    rw [computeMerkleRoot]
    refine spells_copy row ?_
    rw [Hash256.bytes, Hash256.length_val, Nat.mul_zero, BitVec.add_zero]
    exact copied

set_option maxRecDepth 65536 in
/-- The function returns. -/
theorem merkleExit {post : State → Prop} (host : Host p lib fs)
    (site : MerkleSite p H v b n cap r m) (saved : InsertSaved p fs r m heap)
    (u4 : u 4 = r 4 - 104#64) (u12 : u 12 = r 7) (df : Forward u)
    (next : ∀ q g, q 0 = r 7 → q 4 = r 4 + 8#64 → Keeps Wide.saved q r → Forward q →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 408#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  have link := site.link
  have stack := site.stack
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- `ComputeMerkleRoot` stores the root and the flag of the model. -/
theorem leads_computeMerkleRoot (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : MerkleCover p lib H) (site : MerkleSite p H v b n cap r m)
    (row : Row (user p) H v b cap xs m) (size : xs.length = n)
    (room : ∃ j, H.room m (j + units (64 * n))) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase, r, g, m, fs⟩
      (Handed H ⟨coreAMD64ComputeMerkleRootBase, r, g, m, fs⟩ (rootRanges v b cap (callView r))
        fun q heap => q 0 = r 7 ∧
          ∃ c size, Rooted (user p) H v b n cap (callView r) m xs c size heap) := by
  refine from_there (leads_merkleBottom host code site cover room row size) fun u g mid now => ?_
  obtain ⟨c, size, ys, f', stage, few, u8, u13, root, flag⟩ := now
  refine from_there (merkleFlag host site stage)
    fun q g flagged ⟨same, saved, one, hashes, stored⟩ => ?_
  subst same
  refine from_there (merkleResult host site saved stage.regs stage.level few hashes u8 u13)
    fun q g heap ⟨saved, two, spelled, q4, q12, df⟩ => ?_
  refine merkleExit host site saved (q4.trans stage.regs.u4) q12 df fun q g q0 top kept df => ?_
  rw [root] at spelled
  have flag' : r 2 ≠ 0#64 →
      readLE heap (r 2) 1 = if (computeMerkleRoot xs).2 then 1#64 else 0#64 := by
    intro asked
    obtain ⟨own, taken, first, second, third, fourth⟩ := site.flag.resolve_left asked
    have copy : Copy flagged heap (r 2) (r 2) 1 := changes_copy two (by simpa using third)
    have stored := stored asked
    rw [flag asked, Bool.false_or] at stored
    rw [← stored]
    x_fact
  have all : Changes (resultRanges (callView r)) mid heap := by
    refine (changes_parts one ?_).trans (changes_parts two ?_)
    · simpa using .inl Part.refl
    · simpa using .inr (.inl Part.refl)
  obtain ⟨keeps, done⟩ := stage.level.stored site.view all spelled flag'
  exact handed_back rfl top kept df keeps ⟨q0, c, size, done⟩

end BtcLean.Impl.ISA.X86.Chain
