import BtcLean.Impl.ISA.RV64.Chain.TxStart
import BtcLean.Impl.ISA.X86.Chain.SizePrefix
import BtcLean.Impl.ISA.X86.Chain.TxSizes

/-!
  # The first three checks of CheckTransaction in Core on x86-64

  The function rejects a transaction without inputs, one without outputs and one with too
  many bytes.

  Checked claims:
  * `txStart`: the code comes to the first two rejections exactly if the lists are empty.
  * `txSized`: it comes to the third one exactly if the size is above the limit.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt OutputAt Rows inputsSize outputsSize prefixSize
  rows_none stripped_parts Later Since taken_part add_sub_cancel_word count_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {tx : Tx} {f g : Flags} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The tests for missing inputs and outputs. -/
theorem txStart (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (site : TxSite p H tx r m)
    (noInputs : ∀ u g heap, TxStage p H fs 0 r m u heap → tx.body.inputs.val = [] →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1082#64, u, g, heap, fs⟩ post)
    (noOutputs : ∀ u g heap, TxStage p H fs 0 r m u heap → tx.body.outputs.val = [] →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 824#64, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, TxStage p H fs 0 r m u heap → TxEnds r m u →
      u 15 = readLE m (r 7 + 24#64) 8 →
      tx.body.inputs.val ≠ [] → tx.body.outputs.val ≠ [] →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 79#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase, r, f, m, fs⟩ post := by
  obtain ⟨link, df, stack, top, stackTaken, object, _, _, _, _, _⟩ := site
  obtain ⟨shown, fixed⟩ := object.object.user
  obtain ⟨_, start, first, last, room, _⟩ := object.inputs
  obtain ⟨_, start', first', last', room', _⟩ := object.outputs
  simp only [BitVec.add_assoc, addLiterals] at last'
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkTransaction
  have later : Later (user p) m m := .refl
  x_run code' 79 824 1082
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 4824#64, 4824)] m fin ∧ Later (user p) m fin) ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨saved, stores, later⟩
  have step : Since H [] [(r 4 - 4824#64, 4824)] 0 m fin :=
    .changes stores (by simpa using taken_part stackTaken (by region))
  have code' := saved.code .checkTransaction
  refine leads_branch (fun none => ?_) fun some => ?_
  · refine noInputs _ _ fin ⟨saved, ?_, later, step⟩
      (List.eq_nil_of_length_eq_zero (rows_none (by decide) room none.symm))
    constructor <;> x_fact
  x_run code' 79 824
  refine leads_branch (fun none => ?_) fun some' => ?_
  · refine noOutputs _ _ fin ⟨saved, ?_, later, step⟩
      (List.eq_nil_of_length_eq_zero (rows_none (by decide) room' none))
    constructor <;> x_fact
  · refine next _ _ fin ⟨saved, ?_, later, step⟩ ?_ ?_ (fun none => some (by simp [none]))
      fun none => some' (by simp [none])
    · constructor <;> x_fact
    · constructor <;> x_fact
    · x_fact

/-- A part of the stack that the function changes. -/
theorem TxStage.store {c : Nat} {mid : Memory} {S : List (Word × Nat)}
    (stage : TxStage p H fs c r m u heap) (site : TxSite p H tx r m)
    (stores : Changes S heap mid) (inside : ∀ q ∈ S, Part q (r 4 - 4824#64, 4824)) :
    Since H [] [(r 4 - 4824#64, 4824)] c m mid := by
  refine stage.step.trans (d := 0) (.changes stores fun q mem => ?_) (by simp) fun q mem =>
    .inl ⟨_, .head _, inside q mem⟩
  exact taken_part (stage.step.owned site.stackTaken) ((inside q mem).trans (.head (by decide)))

/-- The state behind the loop over the inputs. The counting stream is on the stack. -/
structure TxCounting (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop extends
    TxStage p H fs 0 r m u heap, TxEnds r m u where
  /-- The first output. -/
  u15 : u 15 = readLE m (r 7 + 24#64) 8
  /-- The stream. -/
  u7 : u 7 = r 4 - 232#64
  /-- The stream leads to its counter. -/
  stream : readLE heap (r 4 - 224#64) 8 = r 4 - 240#64

set_option maxRecDepth 65536 in
/-- The sizes of the inputs. -/
theorem txSizeInputs (host : Host p lib fs) (site : TxSite p H tx r m)
    (stage : TxStage p H fs 0 r m u heap) (ends : TxEnds r m u)
    (u15 : u 15 = readLE m (r 7 + 24#64) 8) (some : tx.body.inputs.val ≠ []) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 79#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckTransactionBase + 256#64) fs fun u heap =>
        TxCounting p H fs r m u heap ∧ u 0 = 4#64 +
          BitVec.ofNat 64 (prefixSize tx.body.inputs.val.length +
            inputsSize tx.body.inputs.val)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid) site
  obtain ⟨link, _, stack, top, stackTaken, object, _, _, _, _, _⟩ := site
  obtain ⟨_, start, first, last, room, rows⟩ := object.inputs
  clear object
  generalize tx.body.inputs.val = xs at *
  obtain ⟨saved, ⟨u4, u12, df⟩, later, step⟩ := stage
  obtain ⟨u5, u14, u3, u13⟩ := ends
  have u14' := u14.trans first
  have u3' := u3.trans last
  have ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkTransaction
  x_run code' 199
  simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := xs.length) (by decide) (by omega)]
  simp only [Lanes.apply] at *
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 272#64, 64)] heap fin ∧ Later (user p) m fin ∧
    readLE fin (r 4 - 272#64) 8 = 8517422#64 ∧ readLE fin (r 4 - 256#64) 8 = r 4 - 232#64 ∧
    readLE fin (r 4 - 224#64) 8 = r 4 - 240#64 ∧ readLE fin (r 4 - 240#64) 8 = 4#64)
    ⟨?_, by region, by assumption, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg saved
  rintro fin ⟨saved, stores, later, ret, spill, stream, total⟩
  have code := saved.code
  x_call leads_prefixSize host code (counter := r 4 - 240#64) (link := by
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551344#64 = r 4 - 272#64 by x_fact, ret, Canonical]
    decide) with q out changes added
  replace added : readLE out (r 4 - 240#64) 8 =
      4#64 + BitVec.ofNat 64 (prefixSize xs.length) := by
    rwa [toNat_small (by omega), show r 4 + 18446744073709551376#64 = r 4 - 240#64 by x_fact,
      total] at added
  have code' := code .checkTransaction
  x_run code' 199
  have step := store [(r 4 - 296#64, 88)] out (by region) (by simpa using by region)
  clear stores
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  refine from_there (txInputs (b := start) (w := 4#64 + BitVec.ofNat 64 (prefixSize
    (x :: xs).length)) code (rows.frozen later) room (by x_fact) (by x_fact) (by x_fact) rfl)
    fun v g fin' ⟨same, keeps, v0⟩ => ?_
  subst same
  obtain ⟨_, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  refine reached ⟨⟨⟨?_, ?_, later, step⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · constructor <;> x_fact
  · constructor <;> x_fact
  · constructor <;> x_fact
  · x_fact
  · x_fact
  · x_fact
  · rw [v0, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 65536 in
/-- The sizes of the outputs. -/
theorem txSizeOutputs {w : Word} (host : Host p lib fs) (site : TxSite p H tx r m)
    (now : TxCounting p H fs r m u heap) (u0 : u 0 = w) (some : tx.body.outputs.val ≠ []) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 256#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckTransactionBase + 392#64) fs fun u heap =>
        TxStage p H fs 0 r m u heap ∧ TxEnds r m u ∧ u 6 = readLE m (r 7 + 24#64) 8 ∧ u 0 = w +
          BitVec.ofNat 64 (prefixSize tx.body.outputs.val.length +
            outputsSize tx.body.outputs.val)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  obtain ⟨link, _, stack, top, stackTaken, object, _, _, _, _, _⟩ := site
  obtain ⟨_, start, first, last, room, rows⟩ := object.outputs
  simp only [BitVec.add_assoc, addLiterals] at last
  clear object
  generalize tx.body.outputs.val = xs at *
  obtain ⟨⟨saved, ⟨u4, u12, df⟩, later, step⟩, ⟨u5, u14, u3, u13⟩, u15, u7, stream⟩ := now
  have u15' := u15.trans first
  have u13' := u13.trans last
  have ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkTransaction
  x_run code' 340
  simp only [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := xs.length) (by decide) (by omega)]
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 272#64, 64)] heap fin ∧ Later (user p) m fin ∧
    readLE fin (r 4 - 272#64) 8 = 8517554#64 ∧
    readLE fin (r 4 - 224#64) 8 = r 4 - 240#64 ∧ readLE fin (r 4 - 240#64) 8 = w)
    ⟨?_, by region, by assumption, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg saved
  rintro fin ⟨saved, stores, later, ret, stream, total⟩
  have code := saved.code
  x_call leads_prefixSize host code (counter := r 4 - 240#64) (link := by
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551344#64 = r 4 - 272#64 by x_fact, ret, Canonical]
    decide) with q out changes added
  replace added : readLE out (r 4 - 240#64) 8 = w + BitVec.ofNat 64 (prefixSize xs.length) := by
    rwa [toNat_small (by omega), show r 4 + 18446744073709551376#64 = r 4 - 240#64 by x_fact,
      total] at added
  have code' := code .checkTransaction
  x_run code' 340
  have step := store [(r 4 - 296#64, 88)] out (by region) (by simpa using by region)
  clear stores
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  refine from_there (txOutputs (b := start) (w := w + BitVec.ofNat 64 (prefixSize
    (x :: xs).length)) code (rows.frozen later) room (by x_fact) (by x_fact) (by x_fact) rfl)
    fun v g fin' ⟨same, keeps, v0⟩ => ?_
  subst same
  obtain ⟨_, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  refine reached ⟨⟨?_, ?_, later, step⟩, ?_, ?_, ?_⟩
  · constructor <;> x_fact
  · constructor <;> x_fact
  · constructor <;> x_fact
  · x_fact
  · rw [v0, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 65536 in
/-- The test of the size. -/
theorem txSized (host : Host p lib fs) (site : TxSite p H tx r m)
    (stage : TxStage p H fs 0 r m u heap) (ends : TxEnds r m u)
    (u15 : u 15 = readLE m (r 7 + 24#64) 8) (someIn : tx.body.inputs.val ≠ [])
    (someOut : tx.body.outputs.val ≠ [])
    (oversize : ∀ u g heap, TxStage p H fs 0 r m u heap →
      ¬tx.strippedSize * Consensus.witnessScaleFactor ≤ Consensus.maxBlockWeight →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 429#64, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, TxStage p H fs 0 r m u heap → TxEnds r m u →
      tx.strippedSize * Consensus.witnessScaleFactor ≤ Consensus.maxBlockWeight →
      u 6 = readLE m (r 7 + 24#64) 8 → u 2 = 0#64 → u 1 = BitVec.ofNat 64 Consensus.maxMoney →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 626#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 79#64, u, g, heap, fs⟩ post := by
  refine from_there (txSizeInputs host site stage ends u15 someIn) fun u g heap ⟨now, u0⟩ => ?_
  refine from_there (txSizeOutputs host site now u0 someOut) fun u g heap ⟨now, ends, u6, u0⟩ => ?_
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  obtain ⟨link, _, stack, top, stackTaken, _, _, _, _, _, small⟩ := site
  have total : u 0 = BitVec.ofNat 64 (tx.strippedSize - 4) := by
    rw [u0, stripped_parts, Nat.add_sub_cancel]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  have large : 4 ≤ tx.strippedSize := by rw [stripped_parts]; omega
  clear u0
  generalize tx.strippedSize = size at *
  obtain ⟨⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩, ⟨u4, u12, df⟩, later, step⟩ := now
  obtain ⟨u5, u14, u3, u13⟩ := ends
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkTransaction
  x_run code' 429 626
  have sum : BitVec.ofNat 64 (size - 4) + 4#64 = BitVec.ofNat 64 size := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel large]
  have weight : (BitVec.ofNat 64 size <<< 2).toNat = size * 4 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  simp only [sum, weight] at *
  have step := store [(r 4 - 240#64, 8)]
    (storeLE 8 heap (r 4 + 18446744073709551376#64) (BitVec.ofNat 64 size)) (by region)
    (by simpa using by region)
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine next _ _ _ ⟨?_, ?_, later, step⟩ ?_ (by
      simpa [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] using yes) (by x_fact)
      (by x_fact) (by x_fact; rfl)
    · constructor <;> x_fact
    · constructor <;> x_fact
    · constructor <;> x_fact
  · refine oversize _ _ _ ⟨?_, ?_, later, step⟩ (by
      simpa [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] using no)
    · constructor <;> x_fact
    · constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
