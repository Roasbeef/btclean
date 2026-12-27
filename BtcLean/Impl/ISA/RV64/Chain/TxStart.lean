import BtcLean.Impl.ISA.RV64.Chain.TxSizes

/-!
  # The first three checks of CheckTransaction in Core on RV64

  The function rejects a transaction without inputs, one without outputs and one with too
  many bytes.

  Checked claims:
  * `txStart`: the code comes to the first two rejections exactly if the lists are empty.
  * `txSized`: it comes to the third one exactly if the size is above the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {tx : Tx} {post : State → Prop}

/-- A vector without records ends where it starts. -/
theorem rows_none {b : Word} {step n : Nat} (pos : 0 < step) (room : b.toNat + step * n < 2 ^ 63)
    (same : b + BitVec.ofNat 64 (step * n) = b) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact absurd same (some_rows pos room)

set_option maxRecDepth 65536 in
/-- The tests for missing inputs and outputs. -/
theorem txStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (site : TxSite p H tx r m)
    (noInputs : ∀ u heap, TxStage p lib H cell 0 r m u heap → tx.body.inputs.val = [] →
      Leads p lib ⟨coreRV64CheckTransactionBase + 694#64, u, heap⟩ post)
    (noOutputs : ∀ u heap, TxStage p lib H cell 0 r m u heap → tx.body.outputs.val = [] →
      Leads p lib ⟨coreRV64CheckTransactionBase + 454#64, u, heap⟩ post)
    (next : ∀ u heap, TxStage p lib H cell 0 r m u heap → TxEnds r m u →
      tx.body.inputs.val ≠ [] → tx.body.outputs.val ≠ [] →
      Leads p lib ⟨coreRV64CheckTransactionBase + 62#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase, r, m⟩ post := by
  obtain ⟨link, stack, stackTaken, object, _, _, _, _, _, _⟩ := site
  obtain ⟨shown, fixed⟩ := object.object
  obtain ⟨_, start, first, last, room, _⟩ := object.inputs
  obtain ⟨_, start', first', last', room', _⟩ := object.outputs
  simp only [BitVec.add_assoc, addLiterals] at last'
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .checkTransaction
  have later : Later p m m := .refl
  rv_run code' 62 454 694
  refine leads_pause (known := fun fin => TxSaved p lib cell r fin ∧
    Changes [(r 2 - 4816#64, 4816)] m fin ∧ Later p m fin) ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> rv_fact
  rintro fin ⟨saved, stores, later⟩
  have step : Since H [] [(r 2 - 4816#64, 4816)] 0 m fin :=
    .changes stores (by simpa using stackTaken)
  have code' := saved.code .checkTransaction
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  refine leads_branch (fun none => ?_) fun some => ?_
  · refine noInputs _ fin ⟨saved, ?_, later, step⟩
      (List.eq_nil_of_length_eq_zero (rows_none (by decide) room none))
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  rv_run code' 62 454
  refine leads_branch (fun none => ?_) fun some' => ?_
  · refine noOutputs _ fin ⟨saved, ?_, later, step⟩
      (List.eq_nil_of_length_eq_zero (rows_none (by decide) room' none.symm))
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  · refine next _ fin ⟨saved, ?_, later, step⟩ ?_ (fun none => some (by simp [none]))
      fun none => some' (by simp [none])
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact

/-- The size of the transaction in the words of the rule. -/
theorem stripped_parts (tx : Tx) : tx.strippedSize = 4 + (prefixSize tx.body.inputs.val.length +
    inputsSize tx.body.inputs.val) + (prefixSize tx.body.outputs.val.length +
    outputsSize tx.body.outputs.val) + 4 := by
  rw [Tx.strippedSize, body_length, coreSize]
  omega

/-- The state behind the loop over the inputs. The counting stream is on the stack. -/
structure TxCounting (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop extends
    TxStage p lib H cell 0 r m u heap, TxEnds r m u where
  /-- The stream. -/
  u23 : u 23 = r 2 - 264#64
  /-- The stream leads to its counter. -/
  stream : readLE heap (r 2 - 256#64) 8 = r 2 - 272#64

/-- A part of the stack that the function changes. -/
theorem TxStage.store {c : Nat} {mid : Memory} {S : List (Word × Nat)}
    (stage : TxStage p lib H cell c r m u heap) (site : TxSite p H tx r m)
    (stores : Changes S heap mid) (inside : ∀ q ∈ S, Part q (r 2 - 4816#64, 4816)) :
    Since H [] [(r 2 - 4816#64, 4816)] c m mid := by
  refine stage.step.trans (d := 0) (.changes stores fun q mem => ?_) (by simp) fun q mem =>
    .inl ⟨_, .head _, inside q mem⟩
  exact taken_part (stage.step.owned site.stackTaken) (inside q mem)

set_option maxRecDepth 65536 in
/-- The sizes of the inputs. -/
theorem txSizeInputs (site : TxSite p H tx r m) (stage : TxStage p lib H cell 0 r m u heap)
    (ends : TxEnds r m u) (some : tx.body.inputs.val ≠ []) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 62#64, u, heap⟩
      (Reached (coreRV64CheckTransactionBase + 192#64) fun u heap =>
        TxCounting p lib H cell r m u heap ∧ u 12 = 4#64 +
          BitVec.ofNat 64 (prefixSize tx.body.inputs.val.length +
            inputsSize tx.body.inputs.val)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid) site
  obtain ⟨link, stack, stackTaken, object, _, _, _, inverses, _, _⟩ := site
  obtain ⟨_, start, first, last, room, rows⟩ := object.inputs
  clear object
  generalize tx.body.inputs.val = xs at *
  obtain ⟨saved, ⟨u2, u18, u19, kept⟩, later, step⟩ := stage
  obtain ⟨u9, u22, u8, u20, u21⟩ := ends
  have u22' := u22.trans first
  have u8' := u8.trans last
  obtain ⟨⟨inShown, inFixed, inValue⟩, _, _⟩ := inverses.words
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  have code' := code .checkTransaction
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have inValue' : readLE heap 9417776#64 8 = 5675921253449092805#64 := by
    have := fixed_copy later inFixed
    rv_fact
  rv_run code' 146
  simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := xs.length) (by decide) (by omega)]
  refine leads_pause (known := fun fin => TxSaved p lib cell r fin ∧
    Changes [(r 2 - 272#64, 24)] heap fin ∧ Later p m fin ∧
    readLE fin (r 2 - 256#64) 8 = r 2 - 272#64 ∧ readLE fin (r 2 - 272#64) 8 = 4#64)
    ⟨?_, by region, by assumption, by rv_fact, by rv_fact⟩ ?_
  · constructor <;> rv_fact
  rintro fin ⟨⟨host, code, _⟩, stores, later, stream, total⟩
  have code' := code .checkTransaction
  have stream' : readLE fin (r 2 + 18446744073709551352#64 + 8#64) 8 = r 2 - 272#64 := by rv_fact
  rv_call (leads_prefixSize (counter := r 2 - 272#64)) with q out changes added
  rw [toNat_small (by omega), total] at added
  have step := store [(r 2 - 304#64, 56)] out (by region) (by simpa using by region)
  rv_run code' 146
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  refine (txInputs (b := start) (w := 4#64 + BitVec.ofNat 64 (prefixSize (x :: xs).length)) code
    (rows.frozen later) room (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact) rfl).mono ?_
  rintro ⟨_, w, out⟩ ⟨pc, same, keeps, w12⟩
  dsimp only at pc same keeps w12
  subst pc same
  refine ⟨rfl, ⟨⟨?_, ?_, later, step⟩, ?_, by rv_fact, by rv_fact⟩, ?_⟩
  · constructor <;> rv_fact
  · constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  · dsimp only
    rw [w12, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 65536 in
/-- The sizes of the outputs. -/
theorem txSizeOutputs {w : Word} (site : TxSite p H tx r m)
    (now : TxCounting p lib H cell r m u heap) (u12 : u 12 = w) (some : tx.body.outputs.val ≠ []) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 192#64, u, heap⟩
      (Reached (coreRV64CheckTransactionBase + 270#64) fun u heap =>
        TxCounting p lib H cell r m u heap ∧ u 12 = u 20 ∧ u 13 = w +
          BitVec.ofNat 64 (prefixSize tx.body.outputs.val.length +
            outputsSize tx.body.outputs.val)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  obtain ⟨link, stack, stackTaken, object, _, _, _, inverses, _, _⟩ := site
  obtain ⟨_, start, first, last, room, rows⟩ := object.outputs
  simp only [BitVec.add_assoc, addLiterals] at last
  clear object
  generalize tx.body.outputs.val = xs at *
  obtain ⟨⟨saved, ⟨u2, u18, u19, kept⟩, later, step⟩, ⟨u9, u22, u8, u20, u21⟩, u23, stream⟩ := now
  have u20' := u20.trans first
  have u21' := u21.trans last
  obtain ⟨_, ⟨outShown, outFixed, outValue⟩, _⟩ := inverses.words
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  have code' := code .checkTransaction
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have outValue' : readLE heap 9389240#64 8 = 14757395258967641293#64 := by
    have := fixed_copy later outFixed
    rv_fact
  rv_run code' 236
  simp only [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := xs.length) (by decide) (by omega)]
  refine leads_pause (known := fun fin => TxSaved p lib cell r fin ∧
    Changes [(r 2 - 272#64, 24)] heap fin ∧ Later p m fin ∧
    readLE fin (r 2 - 256#64) 8 = r 2 - 272#64 ∧ readLE fin (r 2 - 272#64) 8 = w)
    ⟨?_, by region, by assumption, by rv_fact, by rv_fact⟩ ?_
  · constructor <;> rv_fact
  rintro fin ⟨⟨host, code, _⟩, stores, later, stream, total⟩
  have code' := code .checkTransaction
  have stream' : readLE fin (r 2 + 18446744073709551352#64 + 8#64) 8 = r 2 - 272#64 := by rv_fact
  rv_call (leads_prefixSize (counter := r 2 - 272#64)) with q out changes added
  rw [toNat_small (by omega), total] at added
  have step := store [(r 2 - 304#64, 56)] out (by region) (by simpa using by region)
  rv_run code' 236
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  refine (txOutputs (b := start) (w := w + BitVec.ofNat 64 (prefixSize (x :: xs).length)) code
    (rows.frozen later) room (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact) rfl).mono ?_
  rintro ⟨_, w', out⟩ ⟨pc, same, keeps, w13⟩
  dsimp only at pc same keeps w13
  subst pc same
  refine ⟨rfl, ⟨⟨?_, ?_, later, step⟩, ?_, by rv_fact, by rv_fact⟩, by rv_fact, ?_⟩
  · constructor <;> rv_fact
  · constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  · dsimp only
    rw [w13, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 65536 in
/-- The test of the size. -/
theorem txSized (site : TxSite p H tx r m) (stage : TxStage p lib H cell 0 r m u heap)
    (ends : TxEnds r m u) (someIn : tx.body.inputs.val ≠ []) (someOut : tx.body.outputs.val ≠ [])
    (oversize : ∀ u heap, TxStage p lib H cell 0 r m u heap →
      ¬tx.strippedSize * Consensus.witnessScaleFactor ≤ Consensus.maxBlockWeight →
      Leads p lib ⟨coreRV64CheckTransactionBase + 612#64, u, heap⟩ post)
    (next : ∀ u heap, TxStage p lib H cell 0 r m u heap → TxEnds r m u →
      tx.strippedSize * Consensus.witnessScaleFactor ≤ Consensus.maxBlockWeight →
      u 12 = u 20 → u 14 = 0#64 →
      Leads p lib ⟨coreRV64CheckTransactionBase + 290#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 62#64, u, heap⟩ post := by
  refine (txSizeInputs site stage ends someIn).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now, u12⟩
  dsimp only at pc now u12
  subst pc
  refine (txSizeOutputs site now u12 someOut).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now, u12, u13⟩
  dsimp only at pc now u12 u13
  subst pc
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  obtain ⟨link, stack, stackTaken, _, _, _, _, _, _, small⟩ := site
  have total : u 13 = BitVec.ofNat 64 (tx.strippedSize - 4) := by
    rw [u13, stripped_parts, Nat.add_sub_cancel]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  have large : 4 ≤ tx.strippedSize := by rw [stripped_parts]; omega
  clear u13
  generalize tx.strippedSize = size at *
  obtain ⟨⟨saved, ⟨u2, u18, u19, kept⟩, later, step⟩, ⟨u9, u22, u8, u20, u21⟩, u23, stream⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  have code' := code .checkTransaction
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  rv_run code' 290 612
  have sum : BitVec.ofNat 64 (size - 4) + 4#64 = BitVec.ofNat 64 size := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel large]
  have weight : (BitVec.ofNat 64 size <<< 2).toNat = size * 4 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  simp only [sum, weight] at *
  have step := store [(r 2 - 272#64, 8)]
    (Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551344#64) (BitVec.ofNat 64 size)) (by region)
    (by simpa using by region)
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine oversize _ _ ⟨?_, ?_, later, step⟩ (by
      simpa [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] using yes)
    · constructor <;> rv_fact
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
  · refine next _ _ ⟨?_, ?_, later, step⟩ ?_ (by
      simpa [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] using no) (by rv_fact)
      (by rv_fact)
    · constructor <;> rv_fact
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
