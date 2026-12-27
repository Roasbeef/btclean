import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Tally

/-!
  # The weight of a block in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `strippedSize`, `totalSize`: the function computes the sizes of the block without and with
    witnesses.
  * `weighed`: it goes on to the rejection exactly if the weight is above the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a start last : Word} {b : BtcLean.Block} {P : ChainParams}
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
theorem strippedSize (site : Site p H P a rest b r m) (now : Closing p lib H cell c r m u heap)
    (u18 : u 18 = r 10) (first : readLE m (r 10 + 80#64) 8 = start)
    (behind : readLE m (r 10 + 88#64) 8 = last)
    (len : last = start + BitVec.ofNat 64 (16 * b.txs.val.length))
    (room : start.toNat + 16 * b.txs.val.length < 2 ^ 63)
    (rows : Rows p (TxRefAt p) 16 start b.txs.val m) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 742#64, u, heap⟩
      (Reached (tallyExit false) fun u' heap' =>
        Tallying false p lib H cell c r m u' heap' ∧ u' 8 = start ∧ u' 19 = last ∧
        u' 23 = BitVec.ofNat 64 b.txs.val.length ∧
        readLE heap' (r 2 - 752#64) 8 = BitVec.ofNat 64 b.strippedSize) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  have ⟨shown, fixed⟩ := site.txs.header
  have parts := stripped_parts (b := b) (by omega)
  obtain ⟨saved, u2, u9, u20, u21, kept, later, step, fresh⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .contextualCheckBlock
  have cells := fixed_copy later fixed
  have first' : readLE heap (r 10 + 80#64) 8 = start := by rv_fact
  have behind' : readLE heap (r 10 + 88#64) 8 = last := by rv_fact
  clear cells
  subst len
  rv_run code'
  rw [record_count (by omega)]
  refine leads_pause (known := fun fin => Saved p lib cell r fin ∧
    Changes [(r 2 - 752#64, 8), (r 2 - 720#64, 16)] heap fin ∧ Later p m fin ∧
    readLE fin (r 2 - 712#64) 8 = r 2 - 752#64 ∧ readLE fin (r 2 - 752#64) 8 = 80#64)
    ⟨?_, by region, by assumption, by rv_fact, by rv_fact⟩ ?_
  · constructor <;> rv_fact
  clear s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 sg host code code'
  rintro fin ⟨⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩,
    stores, later, stream, total⟩
  have code' := code .contextualCheckBlock
  have stream' : readLE fin (r 2 + 18446744073709550896#64 + 8#64) 8 = r 2 - 752#64 := by rv_fact
  rv_call (leads_prefixSize (counter := r 2 - 752#64)) with q out changes added
  rw [toNat_small (by omega), total] at added
  have step := store [(r 2 - 832#64, 32), (r 2 - 752#64, 8), (r 2 - 720#64, 16)] out
    (by region) (by simpa using ⟨by region, by region, by region⟩)
  clear stores
  obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil site.some
  have more : start + BitVec.ofNat 64 (16 * b.txs.val.length) ≠ start := by
    rw [cons] at room ⊢
    exact some_rows (by decide) room
  rv_run code' 800
  rw [ite_eq_right (Ne.symm more)]
  rv_run code' 800
  refine (tallyLoop (allow := false) (cell := cell) (H := H) (c := c) (tx := x) (xs := xs)
    (last := start + BitVec.ofNat 64 (16 * b.txs.val.length)) stack site.stackTaken site.stateGap
    site.inverses ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by assumption, step.1, step.2⟩, ?_, ?_⟩
    (by rw [← cons]; exact rows.frozen (by assumption)) (by rw [← cons]; exact room) ?_ ?_
    (by rw [cons]) added).mono ?_
  case refine_1 => constructor <;> rv_fact
  case refine_6 => rv_keeps
  case refine_7 =>
    change _ = r 2 - 720#64
    dsimp only [tallyBase]
    rv_fact
  case refine_8 =>
    change readLE out (r 2 - 720#64 + 8#64) 8 = r 2 - 752#64
    rv_fact
  case refine_9 =>
    dsimp only [tallyCursor]
    rv_fact
  case refine_11 =>
    rintro ⟨pc, w, fin⟩ ⟨at_, now, keeps, _, sum⟩
    refine ⟨at_, now, ?_, ?_, ?_, ?_⟩
    · refine (keeps 8 (by decide)).trans ?_
      rv_fact
    · refine (keeps 19 (by decide)).trans ?_
      rv_fact
    · refine (keeps 23 (by decide)).trans ?_
      rv_fact
    · refine sum.trans ?_
      rw [← cons, show 80#64 = BitVec.ofNat 64 80 from rfl, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, ← parts]
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The size with witnesses. -/
theorem totalSize {w : Word} (site : Site p H P a rest b r m)
    (now : Tallying false p lib H cell c r m u heap) (u8 : u 8 = start)
    (u19 : u 19 = start + BitVec.ofNat 64 (16 * b.txs.val.length))
    (u23 : u 23 = BitVec.ofNat 64 b.txs.val.length)
    (room : start.toNat + 16 * b.txs.val.length < 2 ^ 63)
    (rows : Rows p (TxRefAt p) 16 start b.txs.val m) (stripped : readLE heap (r 2 - 752#64) 8 = w) :
    Leads p lib ⟨tallyExit false, u, heap⟩ (Reached (tallyExit true) fun u' heap' =>
      Tallying true p lib H cell c r m u' heap' ∧ u' 22 = w <<< 1 + w ∧
      readLE heap' (r 2 - 744#64) 8 = BitVec.ofNat 64 b.size) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  have parts := size_parts (b := b) (by omega)
  obtain ⟨⟨saved, u2, u9, u20, u21, kept, later, step, fresh⟩, -, -⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .contextualCheckBlock
  change Leads p lib ⟨coreRV64ContextualCheckBlockBase + 818#64, u, heap⟩ _
  rv_run code'
  refine leads_pause (known := fun fin => Saved p lib cell r fin ∧
    Changes [(r 2 - 744#64, 24)] heap fin ∧ Later p m fin ∧
    readLE fin (r 2 - 728#64) 8 = r 2 - 744#64 ∧ readLE fin (r 2 - 744#64) 8 = 80#64)
    ⟨?_, by region, by assumption, by rv_fact, by rv_fact⟩ ?_
  · constructor <;> rv_fact
  clear s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 sg host code code' stripped
  rintro fin ⟨⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩,
    stores, later, stream, total⟩
  have code' := code .contextualCheckBlock
  have stream' : readLE fin (r 2 + 18446744073709550880#64 + 8#64) 8 = r 2 - 744#64 := by rv_fact
  rv_call (leads_prefixSize (counter := r 2 - 744#64)) with q out changes added
  rw [toNat_small (by omega), total] at added
  have step := store [(r 2 - 832#64, 32), (r 2 - 744#64, 8), (r 2 - 744#64, 24)] out
    (by region) (by simpa using ⟨by region, by region, by region⟩)
  clear stores
  obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil site.some
  refine (tallyLoop (allow := true) (cell := cell) (H := H) (c := c) (tx := x) (xs := xs)
    (last := start + BitVec.ofNat 64 (16 * b.txs.val.length)) stack site.stackTaken site.stateGap
    site.inverses ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by assumption, step.1, step.2⟩, ?_, ?_⟩
    (by rw [← cons]; exact rows.frozen (by assumption)) (by rw [← cons]; exact room) ?_ ?_
    (by rw [cons]) added).mono ?_
  case refine_1 => constructor <;> rv_fact
  case refine_6 => rv_keeps
  case refine_7 =>
    change _ = r 2 - 736#64
    dsimp only [tallyBase]
    rv_fact
  case refine_8 =>
    change readLE out (r 2 - 736#64 + 8#64) 8 = r 2 - 744#64
    rv_fact
  case refine_9 =>
    dsimp only [tallyCursor]
    rv_fact
  case refine_11 =>
    rintro ⟨pc, w, fin⟩ ⟨at_, now, keeps, _, sum⟩
    refine ⟨at_, now, ?_, ?_⟩
    · refine (keeps 22 (by decide)).trans ?_
      rv_fact
    · refine sum.trans ?_
      rw [← cons, show 80#64 = BitVec.ofNat 64 80 from rfl, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, ← parts]
  all_goals rv_fact

/-- The words of the program add up to the weight. -/
private theorem weight_word (b : BtcLean.Block) :
    BitVec.ofNat 64 b.size + (BitVec.ofNat 64 b.strippedSize <<< 1 +
      BitVec.ofNat 64 b.strippedSize) = BitVec.ofNat 64 b.weight := by
  unfold Block.weight
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The comparison with the limit. -/
theorem weighed (site : Site p H P a rest b r m) (now : Closing p lib H cell c r m u heap)
    (u18 : u 18 = r 10)
    (good : b.WeightWithinLimit → ∀ u heap, Closing p lib H cell c r m u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, heap⟩ post)
    (heavy : ¬b.WeightWithinLimit → ∀ u heap, Closing p lib H cell c r m u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 894#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 742#64, u, heap⟩ post := by
  obtain ⟨start, first, behind, room, rows⟩ := site.txs.rows
  simp only [BitVec.add_assoc, addLiterals] at behind
  refine (strippedSize site now u18 first behind rfl room rows).bind ?_
  rintro ⟨_, q, mid⟩ ⟨rfl, now, u8, u19, u23, stripped⟩
  refine (totalSize site now u8 u19 u23 room rows stripped).bind ?_
  rintro ⟨_, q', fin⟩ ⟨rfl, now, u22, total⟩
  have stack := site.stack
  have small := site.small
  dsimp only at now u22 total
  obtain ⟨⟨saved, u2, u9, u20, u21, kept, later, step, fresh⟩, -, -⟩ := now
  have code' := saved.code .contextualCheckBlock
  change Leads p lib ⟨coreRV64ContextualCheckBlockBase + 878#64, q', fin⟩ _
  rv_run code' 330 894
  rw [weight_word, toInt_small (by omega)]
  refine leads_branch (fun fits => ?_) fun large => ?_
  · refine good ?_ _ fin ⟨saved, ?_, ?_, ?_, ?_, ?_, later, step, fresh⟩
    · unfold Block.WeightWithinLimit maxBlockWeight
      omega
    case refine_6 => rv_keeps
    all_goals rv_fact
  · refine heavy (fun fits => large ?_) _ fin ⟨saved, ?_, ?_, ?_, ?_, ?_, later, step, fresh⟩
    · unfold Block.WeightWithinLimit maxBlockWeight at fits
      omega
    case refine_6 => rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
