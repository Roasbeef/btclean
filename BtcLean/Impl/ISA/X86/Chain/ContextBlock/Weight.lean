import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Weight
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Tally
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Witness
import BtcLean.Impl.ISA.X86.Chain.SizePrefix

/-!
  # The weight of the block in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `strippedSize`, `totalSize`: the function computes the two sizes of the block.
  * `weighed`: it goes on to the rejection exactly if the weight is above the limit.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch FreshState Later Rows Since TxRefAt add_sub_cancel_word
  fixed_copy prefixSize prefixSize_eq record_count some_rows wantedSize)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a start last : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {b : BtcLean.Block} {P : ChainParams}
  {rest : Branch} {c : Nat} {post : State → Prop}

/-- The size of the block without witnesses in the words of the program. -/
private theorem stripped_parts (small : b.txs.val.length < 2 ^ 64) : b.strippedSize =
    80 + prefixSize b.txs.val.length + (b.txs.val.map (wantedSize false)).sum := by
  rw [Block.strippedSize_eq, prefixSize_eq small]
  rfl

/-- The size of the block in the words of the program. -/
private theorem size_parts (small : b.txs.val.length < 2 ^ 64) : b.size =
    80 + prefixSize b.txs.val.length + (b.txs.val.map (wantedSize true)).sum := by
  rw [Block.size_eq, prefixSize_eq small]
  rfl

set_option maxRecDepth 65536 in
/-- The size without witnesses. -/
theorem strippedSize (site : Site p H P a rest b r m) (host : Host p lib fs)
    (now : Closing p H fs c r m u heap) (u12 : u 12 = r 7)
    (good : readLE heap (r 4 - 800#64) 1 = 1#64) (first : readLE m (r 7 + 80#64) 8 = start)
    (behind : readLE m (r 7 + 88#64) 8 = last)
    (len : last = start + BitVec.ofNat 64 (16 * b.txs.val.length))
    (room : start.toNat + 16 * b.txs.val.length < 2 ^ 63)
    (rows : Rows (user p) (TxRefAt (user p)) 16 start b.txs.val m) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 669#64, u, g, heap, fs⟩
      (Reached (tallyExit false) fs fun u' heap' =>
        Tallying false p H fs c r m u' heap' ∧ u' 12 = last ∧
        u' 14 = BitVec.ofNat 64 b.txs.val.length ∧ u' 15 = 1#64 ∧
        readLE heap' (r 4 - 800#64) 8 = start ∧ readLE heap' (r 4 - 784#64) 8 = r 4 - 704#64 ∧
        readLE heap' (r 4 - 712#64) 8 = BitVec.ofNat 64 b.strippedSize) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨shown, fixed⟩ := site.txs.header.user
  have parts := stripped_parts (b := b) (by omega)
  obtain ⟨saved, u4, u5, df, later, step, fresh⟩ := now
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .contextualCheckBlock
  have cells := fixed_copy (p := user p) later fixed
  have first' : readLE heap (r 7 + 80#64) 8 = start := by x_fact
  have behind' : readLE heap (r 7 + 88#64) 8 = last := by x_fact
  clear cells
  subst len
  x_run code'
  have pair (x y : Word) : Lanes.apply (x, 0#64) (y, 0#64) .lowQ = (x, y) := rfl
  have count : (BitVec.ofNat 64 (16 * b.txs.val.length)).sshiftRight 4 =
      BitVec.ofNat 64 b.txs.val.length := by
    have := record_count (b := start) (n := b.txs.val.length) (by omega)
    rwa [add_sub_cancel_word] at this
  simp only [pair, add_sub_cancel_word, count] at code later ⊢
  refine leads_pause (known := fun mid => Changes [(r 4 - 816#64, 152)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 816#64) 8 = 4319070#64 ∧
    readLE mid (r 4 - 800#64) 1 = 1#64 ∧ readLE mid (r 4 - 784#64) 8 = r 4 - 704#64 ∧
    readLE mid (r 4 - 712#64) 8 = 80#64 ∧ readLE mid (r 4 - 672#64) 8 = r 4 - 712#64)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg later pair first' behind' good
  rintro mid ⟨stores, saved, later, ret, good, slot, total, target⟩
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have early (out : Memory) (more : Changes [(r 4 - 840#64, 176)] mid out) :
      Changes [(r 4 - 840#64, 176)] heap out := .trans (by region) more
  clear stores
  have target' : readLE mid (r 4 + 18446744073709550936#64 + 8#64) 8 = r 4 - 712#64 := by x_fact
  x_call (leads_prefixSize (counter := r 4 - 712#64)) with q out changes added
  rw [toNat_small (by omega), show r 4 + 18446744073709550904#64 = r 4 - 712#64 by bv_omega,
    total] at added
  obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil site.some
  have more : start + BitVec.ofNat 64 (16 * b.txs.val.length) ≠ start := by
    rw [cons] at room ⊢
    exact some_rows (by decide) room
  have code' := code .contextualCheckBlock
  x_run code' 808
  rw [ite_eq_right (Ne.symm more)]
  x_run code' 808
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧ Later (user p) m fin ∧
    Changes [(r 4 - 800#64, 8)] out fin ∧ readLE fin (r 4 - 800#64) 8 = start ∧
    readLE fin (r 4 - 784#64) 8 = r 4 - 704#64 ∧ readLE fin (r 4 - 672#64) 8 = r 4 - 712#64 ∧
    readLE fin (r 4 - 712#64) 8 = 80#64 + BitVec.ofNat 64 (prefixSize b.txs.val.length))
    ⟨?_, by assumption, by region, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨saved, later, stores, first, slot, target, total⟩
  have step := store _ fin ((early out (by region)).trans (by region)) (by simpa using by region)
  refine from_there (tallyLoop (allow := false) (c := c) (tx := x) (xs := xs)
    (last := start + BitVec.ofNat 64 (16 * b.txs.val.length)) host stack site.stackTaken
    site.stateGap ⟨⟨saved, by x_fact, by x_fact, by x_fact, later, step.1, step.2⟩, ?_, ?_⟩
    (by rw [← cons]; exact rows.frozen later) (by rw [← cons]; exact room) (by x_fact) (by x_fact)
    (by rw [cons]) total) fun w f last ⟨now, keeps, _, copy, sum⟩ => ?_
  · change _ = r 4 - 680#64
    x_fact
  · change readLE fin (r 4 - 680#64 + 8#64) 8 = r 4 - 712#64
    x_fact
  refine reached ⟨now, (keeps 12 (by simp)).trans ?_, (keeps 14 (by simp)).trans ?_,
    (keeps 15 (by simp)).trans ?_, by x_fact, by x_fact, sum.trans ?_⟩
  iterate 3 x_fact
  rw [← cons, show 80#64 = BitVec.ofNat 64 80 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    ← parts]

set_option maxRecDepth 65536 in
/-- The size with witnesses. -/
theorem totalSize {w : Word} (site : Site p H P a rest b r m) (host : Host p lib fs)
    (now : Tallying false p H fs c r m u heap)
    (u12 : u 12 = start + BitVec.ofNat 64 (16 * b.txs.val.length))
    (u14 : u 14 = BitVec.ofNat 64 b.txs.val.length) (u15 : u 15 = 1#64)
    (first : readLE heap (r 4 - 800#64) 8 = start)
    (slot : readLE heap (r 4 - 784#64) 8 = r 4 - 704#64)
    (room : start.toNat + 16 * b.txs.val.length < 2 ^ 63)
    (rows : Rows (user p) (TxRefAt (user p)) 16 start b.txs.val m)
    (stripped : readLE heap (r 4 - 712#64) 8 = w) :
    Leads p lib ⟨tallyExit false, u, g, heap, fs⟩ (Reached (tallyExit true) fs fun u' heap' =>
      Tallying true p H fs c r m u' heap' ∧ u' 14 = 1#64 ∧ u' 15 = w + (w <<< 1) ∧
      readLE heap' (r 4 - 704#64) 8 = BitVec.ofNat 64 b.size) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have parts := size_parts (b := b) (by omega)
  obtain ⟨⟨saved, u4, u5, df, later, step, fresh⟩, -, -⟩ := now
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .contextualCheckBlock
  change Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 830#64, u, g, heap, fs⟩ _
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 816#64, 152)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 816#64) 8 = 4319173#64 ∧
    readLE mid (r 4 - 800#64) 1 = 1#64 ∧ readLE mid (r 4 - 704#64) 8 = 80#64 ∧
    readLE mid (r 4 - 688#64) 8 = r 4 - 704#64)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact; rfl, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg later first slot stripped
  rintro mid ⟨stores, saved, later, ret, good, total, target⟩
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have early (out : Memory) (more : Changes [(r 4 - 840#64, 176)] mid out) :
      Changes [(r 4 - 840#64, 176)] heap out := .trans (by region) more
  clear stores
  have target' : readLE mid (r 4 + 18446744073709550920#64 + 8#64) 8 = r 4 - 704#64 := by x_fact
  x_call (leads_prefixSize (counter := r 4 - 704#64)) with q out changes added
  rw [toNat_small (by omega), show r 4 + 18446744073709550912#64 = r 4 - 704#64 by bv_omega,
    total] at added
  have low : Changes [(r 4 - 840#64, 176)] heap out := early out (by region)
  have step := store _ out low (by simpa using by region)
  clear low early
  obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil site.some
  have code' := code .contextualCheckBlock
  x_run code' 896
  refine from_there (tallyLoop (allow := true) (c := c) (tx := x) (xs := xs)
    (last := start + BitVec.ofNat 64 (16 * b.txs.val.length)) host stack site.stackTaken
    site.stateGap ⟨⟨?_, by x_fact, by x_fact, by x_fact, by assumption, step.1, step.2⟩, ?_, ?_⟩
    (by rw [← cons]; exact rows.frozen (by assumption)) (by rw [← cons]; exact room) (by x_fact)
    (by x_fact) (by rw [cons]) added) fun w f last ⟨now, keeps, _, copy, sum⟩ => ?_
  · constructor <;> x_fact
  · change _ = r 4 - 696#64
    x_fact
  · change readLE out (r 4 - 696#64 + 8#64) 8 = r 4 - 704#64
    x_fact
  refine reached ⟨now, (keeps 14 (by simp)).trans ?_, (keeps 15 (by simp)).trans ?_, sum.trans ?_⟩
  iterate 2 x_fact
  rw [← cons, show 80#64 = BitVec.ofNat 64 80 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    ← parts]

/-- The words of the program add up to the weight. -/
private theorem weight_word (b : BtcLean.Block) :
    BitVec.ofNat 64 b.strippedSize + (BitVec.ofNat 64 b.strippedSize <<< 1 +
      BitVec.ofNat 64 b.size) = BitVec.ofNat 64 b.weight := by
  unfold Block.weight
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The comparison with the limit. -/
theorem weighed (site : Site p H P a rest b r m) (host : Host p lib fs)
    (now : Closing p H fs c r m u heap) (u12 : u 12 = r 7)
    (one : readLE heap (r 4 - 800#64) 1 = 1#64)
    (good : b.WeightWithinLimit → ∀ u g heap, Closing p H fs c r m u heap → u 0 = 1#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, heap, fs⟩ post)
    (heavy : ¬b.WeightWithinLimit → ∀ u g heap, Closing p H fs c r m u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 942#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 669#64, u, g, heap, fs⟩ post := by
  obtain ⟨start, first, behind, room, rows⟩ := site.txs.rows
  simp only [BitVec.add_assoc, addLiterals] at behind
  refine from_there (strippedSize site host now u12 one first behind rfl room rows)
    fun q f mid ⟨now, u12, u14, u15, first, slot, stripped⟩ => ?_
  refine from_there (totalSize site host now u12 u14 u15 first slot room rows stripped)
    fun q' f fin ⟨now, u14, u15, total⟩ => ?_
  have stack := site.stack
  have small := site.small
  obtain ⟨⟨saved, u4, u5, df, later, step, fresh⟩, -, -⟩ := now
  have code' := saved.code .contextualCheckBlock
  change Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 921#64, q', f, fin, fs⟩ _
  x_run code' 395 942
  rw [weight_word, toInt_small (by omega)]
  refine leads_branch (fun fits => ?_) fun large => ?_
  · refine good ?_ _ _ fin ⟨saved, ?_, ?_, ?_, later, step, fresh⟩ ?_
    · unfold Block.WeightWithinLimit maxBlockWeight
      omega
    all_goals x_fact
  · refine heavy (fun fits => large ?_) _ _ fin ⟨saved, ?_, ?_, ?_, later, step, fresh⟩
    · unfold Block.WeightWithinLimit maxBlockWeight at fits
      omega
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
