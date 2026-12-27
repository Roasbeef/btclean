import BtcLean.Impl.ISA.X86.Chain.HashPairs
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleRound
import BtcLean.Impl.ISA.X86.Chain.MerkleGrow
import BtcLean.Impl.ISA.X86.Chain.MerklePad

/-!
  # One level of Core's merkle computation on x86-64

  A round repeats the last hash of an odd level and then hashes the pairs in place.

  Checked claims:
  * `leads_nextLevel`: the vector then holds the next level.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Level Hashes offsets_ne owned_slice part_slice changes_parts
  changes_copy hash_count half_word row_size row_count hashes_keep)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v b c : Word}
  {n cap size : Nat} {m heap : Memory} {r u : Nat → Word} {g : Flags} {xs : List Hash256}
  {f : Bool}

set_option maxRecDepth 65536 in
/-- The function hashes the pairs. -/
theorem levelHashed (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (cover : lib.Covers (pairLibrary p)) {k : Nat} (count : xs.length = 2 * k) (pos : 0 < k)
    (stage : MerkleStage p H fs v b n cap r m c size xs f u heap) (u0 : u 0 = c)
    (u2 : u 2 = c + BitVec.ofNat 64 (32 * xs.length)) (u3 : u 3 = 1#64) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 112#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 133#64) fs fun q out =>
        InsertSaved p fs r m out ∧ MerkleRegs v f r q ∧ q 3 = 1#64 ∧
        Changes [(c, 32 * k), (r 4 - 4312#64, 4320)] heap out ∧ Copy heap out v v 24 ∧
        Hashes c (foldLevel xs) out) := by
  obtain ⟨saved, level, ⟨u4, u5, u12, u14, u15, df⟩⟩ := stage
  have saved' := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
  have code' := code .computeMerkleRoot
  have ⟨guard, guardFixed, _, _, _⟩ := host
  have vector := site.vector
  have stack := site.stack
  have one := site.one
  have offStack : Apart (r 4 - 4312#64, 4320) (c, 32 * size) :=
    view_stack ▸ (level.apart site.view.stackTaken site.view.two.symm).symm
  have offVector := (level.apart site.vectorTaken site.three.symm).symm
  have short := level.short
  have own := level.row.own
  have fit := level.row.fit
  have row := level.row.row
  have limit : 32 * xs.length < 2 ^ 63 := Nat.lt_of_le_of_lt short (by decide)
  x_run code'
  rw [hash_count limit, count, half_word (by omega)]
  have own' : Owned (reads p) (writes p) 1 (c, 64 * k) := by
    have := owned_slice own (o := 0) (k := 64 * k) (by omega)
    rwa [BitVec.add_zero] at this
  have gap : Apart (r 4 - 4312#64, 4320) (c, 64 * k) := offStack.mono_right (.head (by omega))
  have fewer : Part (c, 32 * k) (c, 32 * size) := .head (by omega)
  have wide : 64 * k < 2 ^ 64 := by omega
  have front : Part (r 4 + 18446744073709551504#64, 8) (r 4 - 4312#64, 4320) := by region
  have pushed (z : Word) : Hashes c xs (storeLE 8 heap (r 4 + 18446744073709551504#64) z) :=
    hashes_keep row (show Changes [(r 4 + 18446744073709551504#64, 8)] heap _ by region) (by
      simpa [count, ← Nat.mul_assoc] using gap.mono front)
  x_call (leads_hashPairs (al := 1) (xs := xs) (k := k) cover (small := wide)
    (row := pushed _)) with q out changes hashed
  have all : Changes [(c, 32 * k), (r 4 - 4208#64, 4104)] heap out := by
    refine (show Changes [(c, 32 * k), (r 4 - 4208#64, 4104)] heap _ by region).trans
      (changes_parts changes ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr (by region)⟩
  clear changes pushed
  have gapStack : Apart (r 4 - 4312#64, 4320) (c, 32 * k) := offStack.mono_right fewer
  have gapVector : Apart (v, 24) (c, 32 * k) := offVector.mono_right fewer
  have gapGuard : Apart (c, 32 * k) (fs + 40#64, 8) :=
    apart_fixed guardFixed own.write fewer .refl
  have frame : Copy heap out (r 4 - 64#64) (r 4 - 64#64) 72 := changes_copy all (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(gapStack.mono (by region)).symm, by region⟩)
  have object : Copy heap out v v 24 := changes_copy all (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨gapVector.symm, (one.mono (by region))⟩)
  have cell : Copy heap out (fs + 40#64) (fs + 40#64) 8 := changes_copy all (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨gapGuard, by region⟩)
  refine reached ⟨?_, ?_, by x_fact, changes_parts all ?_, object, hashed⟩
  · constructor <;> x_fact
  · constructor <;> x_fact
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr (by region)⟩

set_option maxRecDepth 65536 in
/-- The vector gives the free half back. -/
theorem levelHalved (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    {k : Nat} (count : xs.length = 2 * k) (pos : 0 < k) (limit : 32 * xs.length < 2 ^ 63)
    (saved : InsertSaved p fs r m heap) (regs : MerkleRegs v f r u) (u3 : u 3 = 1#64)
    (gap : Apart (v, 24) (r 4 - 64#64, 72)) (first : readLE heap v 8 = c)
    (last : readLE heap (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * xs.length))
    (full : readLE heap (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size)) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 133#64, u, g, heap, fs⟩
      (Reached (if 1 < k then coreAMD64ComputeMerkleRootBase + 210#64
          else coreAMD64ComputeMerkleRootBase + 368#64) fs fun q out =>
        InsertSaved p fs r m out ∧ MerkleRegs v f r q ∧ q 3 = 1#64 ∧
        Changes [(v, 24)] heap out ∧ readLE out v 8 = c ∧
        readLE out (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * k) ∧
        readLE out (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size) ∧ q 8 = c ∧
        q 13 = c + BitVec.ofNat 64 (32 * k) ∧ q 9 = BitVec.ofNat 64 (32 * k) ∧
        q 11 = BitVec.ofNat 64 k ∧ q 6 = BitVec.ofNat 64 k) := by
  obtain ⟨u4, u5, u12, u14, u15, df⟩ := regs
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  have vector := site.vector
  have ⟨guard, guardFixed, _, _, _⟩ := host
  rw [count] at last limit
  x_run code'
  rw [hash_count limit, half_word (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code'
  rw [row_size (by omega)]
  refine leads_branch (fun yes => absurd yes.symm (offsets_ne (by omega) (by omega))) fun _ => ?_
  x_run code' 210 368
  rw [row_count (by omega), toNat_small (by omega)]
  refine leads_pause (known := fun fin => Changes [(v, 24)] heap fin ∧
    InsertSaved p fs r m fin ∧ readLE fin v 8 = c ∧
    readLE fin (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * k) ∧
    readLE fin (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size)) ⟨by region, ?_, ?_⟩ ?_
  · constructor <;> x_fact
  · exact ⟨by x_fact, by x_fact, by x_fact⟩
  rintro fin ⟨stores, saved, first', last', full'⟩
  refine .done ⟨?_, rfl, saved, ?_, by x_fact, stores, first', last', full', by x_fact,
    by x_fact, by x_fact, by x_fact, by x_fact⟩
  · by_cases more : 1 < k
    · rw [ite_eq_left more, ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right more, ite_eq_left (by omega)]
      rfl
  · constructor <;> x_fact

/-- The pairs of an even level give the next level. -/
theorem leads_nextLevel (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (cover : lib.Covers (pairLibrary p)) (some : 1 < xs.length)
    (now : MerklePadded p H fs v b n cap r m xs f u heap) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 112#64, u, g, heap, fs⟩
      (Reached (if 1 < (foldLevel xs).length then coreAMD64ComputeMerkleRootBase + 210#64
          else coreAMD64ComputeMerkleRootBase + 368#64) fs
        (MerkleRound p H fs v b n cap r m (foldLevel xs) f)) := by
  obtain ⟨u3, c, size, ys, stage, u0, u2, even, low, high, next⟩ := now
  rw [← next]
  obtain ⟨k, count⟩ : ∃ k, ys.length = 2 * k := ⟨ys.length / 2, by omega⟩
  have count' : (foldLevel ys).length = k := by rw [foldLevel_length]; omega
  have pos : 0 < k := by omega
  have level := stage.level
  have short := level.short
  have fit := level.row.fit
  have limit : 32 * ys.length < 2 ^ 63 := Nat.lt_of_le_of_lt short (by decide)
  have fewer : Part (c, 32 * k) (c, 32 * size) := .head (by omega)
  have offVector := (level.apart site.vectorTaken site.three.symm).symm
  refine from_there (levelHashed host site cover count pos stage u0 u2 u3)
    fun q g mid ⟨saved, regs, q3, changes, object, hashed⟩ => ?_
  have first : readLE mid v 8 = c := by rw [← level.row.first]; x_fact
  have last : readLE mid (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * ys.length) := by
    rw [← level.row.last]
    x_fact
  have full : readLE mid (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size) := by
    rw [← level.row.full]
    x_fact
  refine (levelHalved host site count pos limit saved regs q3 (site.one.symm.mono_right (by region))
    first last full).mono ?_
  rintro ⟨_, q, g, fin, _⟩ ⟨pc, seg, saved, regs, q3, stores, first', last', full', q8, q13, q9,
    q11, q6⟩
  have next : Level (user p) H v b n cap (callView r) m c size (foldLevel ys) fin := by
    have parts : Changes [(v, 24), (c, 32 * size), (callView r 2 - 4320#64, 4320)] heap mid :=
      changes_parts changes (by
        rw [view_stack]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inr (.inl fewer), .inr (.inr .refl)⟩)
    refine level.changes (parts.trans (changes_parts stores (by simpa using .inl Part.refl)))
      first' (by rw [count']; exact last') full' (hashes_keep hashed stores ?_) ?_ ?_ ?_
    · simpa [count'] using offVector.mono_right fewer
    · omega
    · exact (Nat.mul_le_mul_left 32 (by omega)).trans short
    · omega
  refine ⟨by rw [count']; exact pc, seg, q3, ⟨c, size, ⟨saved, next, regs⟩, q8, ?_⟩, ?_, ?_, ?_⟩
  all_goals rwa [count']

end BtcLean.Impl.ISA.X86.Chain
