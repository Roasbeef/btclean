import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Outputs
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Rule

/-!
  # The start of CheckWitnessMalleation of Core on RV64

  Checked claims:
  * `enter`: the function accepts a block with the flag or without transactions, and
    otherwise it starts one of the two searches.
  * `flags`: the search for witness data decides the rule for a block without a commitment.
  * `outputs`: the search for the commitment gives its index.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u q : Nat → Word} {cell a : Word} {b : BtcLean.Block} {segwit height c : Nat}
  {post : State → Prop} {tx : Tx} {xs : List Tx}

/-- The registers survive the searches. -/
theorem Regs.keep {l : List Nat} (h : Regs cell r u) (keeps : Keeps l q u)
    (all : ∀ j ∈ 2 :: 8 :: 9 :: 18 :: untouched, j ∈ l) : Regs cell r q :=
  ⟨(keeps 2 (all 2 (by simp))).trans h.u2, (keeps 8 (all 8 (by simp))).trans h.u8,
    (keeps 9 (all 9 (by simp))).trans h.u9, (keeps 18 (all 18 (by simp))).trans h.u18,
    fun j mem => (keeps j (all j (by simp only [List.mem_cons] at mem ⊢; tauto))).trans
      (h.kept j mem)⟩

/-- The transactions of the block in registers. -/
structure Ends (p : Permissions) (a : Word) (tx : Tx) (xs : List Tx) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The start. -/
  u15 : u 15 = a
  /-- The end. -/
  u11 : u 11 = a + BitVec.ofNat 64 (16 * (tx :: xs).length)
  /-- The records fit. -/
  room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63
  /-- The records. -/
  rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic|
  (constructor
   case kept => rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The first instructions. -/
theorem enter (site : Site p H segwit height b r m) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m)
    (good : ∀ u heap, Stage p lib H cell 0 r m u heap → b.WitnessMalleationChecked segwit height →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 206#64, u, heap⟩ post)
    (plain : ∀ u heap a tx xs, Stage p lib H cell 0 r m u heap → b.txs.val = tx :: xs →
      Ends p a tx xs u heap → ¬segwit ≤ height →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 216#64, u, heap⟩ post)
    (search : ∀ u heap a tx xs, Stage p lib H cell 0 r m u heap → b.txs.val = tx :: xs →
      Ends p a tx xs u heap → segwit ≤ height →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 54#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase, r, m⟩ post := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have flagGap := site.flagGap
  have flagOwn := site.flag.own
  have flagMeans := site.flag.value
  have wanted := site.wanted
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  have still := fun (heap : Memory) (keep : Later p m heap) => rows.frozen keep
  clear rows
  have code' := code .checkWitnessMalleation
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have later : Later p m m := .refl
  have empty (none : b.txs.val = []) : b.WitnessMalleationChecked segwit height := by
    rw [rule_plain (fun _ => by rw [Block.witnessCommitmentIndex, none]), none]
    simp
  rv_run code' 54 206 216
  refine leads_pause (known := fun fin => Saved p lib cell r fin ∧
    Changes [(r 2 - 16688#64, 16688)] m fin ∧ Later p m fin)
    ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> rv_fact
  clear code' keep
  rintro fin ⟨saved, stores, later⟩
  have step : Since H [] (ranges r) 0 m fin :=
    (Since.changes stores (by simpa using stackTaken)).parts (by simpa using .inr .refl)
  have fresh := site.state.since (Since.changes (H := H) stores (by simpa using stackTaken))
    (by simpa using stateGap)
  have rows := still fin later
  have code' := saved.code .checkWitnessMalleation
  have stage (w : Nat → Word) (regs : Regs cell r w) : Stage p lib H cell 0 r m w fin :=
    ⟨saved, regs, later, step, fresh⟩
  have flag : readLE fin (r 10 + 105#64) 1 = readLE m (r 10 + 105#64) 1 := by rv_fact
  refine leads_branch (fun no => ?_) fun yes => ?_
  · have early : ¬segwit ≤ height := fun le => (wanted.mpr le) no
    rv_run code' 206 216
    rcases txs : b.txs.val with _ | ⟨tx, xs⟩
    · refine leads_branch (fun _ => ?_) fun no =>
        absurd (BitVec.add_zero _).symm no
      refine good _ fin (stage _ ?_) (empty txs)
      registers
    · rw [txs] at room rows
      refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
      refine plain _ fin start tx xs (stage _ ?_) txs ⟨?_, ?_, room, rows⟩ early
      · registers
      · rv_fact
      · rv_fact
  · have late := wanted.mp yes
    rv_run code' 54 206
    refine leads_branch (fun unset => ?_) fun set => ?_
    · rv_run code' 54 206
      rcases txs : b.txs.val with _ | ⟨tx, xs⟩
      · refine leads_branch (fun _ => ?_) fun no =>
        absurd (BitVec.add_zero _).symm no
        refine good _ fin (stage _ ?_) (empty txs)
        registers
      · rw [txs] at room rows
        refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
        refine search _ fin start tx xs (stage _ ?_) txs ⟨?_, ?_, room, rows⟩ late
        · registers
        · rv_fact
        · rv_fact
    · refine good _ fin (stage _ ?_) ((rule_wanted late).mpr (flagMeans set))
      registers

/-- The search for witness data. -/
theorem flags (stage : Stage p lib H cell c r m u heap) (ends : Ends p a tx xs u heap)
    (txs : b.txs.val = tx :: xs) (none : segwit ≤ height → b.witnessCommitmentIndex = -1)
    (good : ∀ u heap, Stage p lib H cell c r m u heap → b.WitnessMalleationChecked segwit height →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 206#64, u, heap⟩ post)
    (bad : ∀ u heap, Stage p lib H cell c r m u heap →
      ¬b.WitnessMalleationChecked segwit height →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 224#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 216#64, u, heap⟩ post := by
  refine (searched stage.saved.code ends.rows ends.room ends.u15 ends.u11).bind ?_
  rw [← txs, ← rule_plain none]
  rintro ⟨_, q, _⟩ ⟨same, keeps, h⟩
  dsimp only at same keeps h
  subst same
  have now : Stage p lib H cell c r m q _ :=
    { stage with regs := stage.regs.keep keeps (by decide) }
  rcases h with ⟨rfl, yes⟩ | ⟨rfl, no⟩
  · exact good _ _ now yes
  · exact bad _ _ now no

/-- The output `k` has the commitment of the block. -/
structure Chosen (tx : Tx) (k : Nat) : Prop where
  /-- The index is valid. -/
  lt : k < tx.body.outputs.val.length
  /-- It is the result of the search. -/
  scan : witnessCommitmentScan (-1) 0 tx.body.outputs.val = k
  /-- The output has a commitment. -/
  good : tx.body.outputs.val[k].isCoreWitnessCommitment = true

/-- The search for the commitment has found the output `k` of the transaction at `d`. -/
structure Found (p : Permissions) (tx : Tx) (k : Nat) (d : Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The transaction. -/
  u28 : u 28 = d
  /-- The index. -/
  u20 : u 20 = BitVec.ofNat 64 k
  /-- The object. -/
  object : TxAt p d tx heap

set_option maxRecDepth 65536 in
/-- The search for the commitment. -/
theorem outputs (stage : Stage p lib H cell c r m u heap) (ends : Ends p a tx xs u heap)
    (txs : b.txs.val = tx :: xs) (inverses : Inverses p heap)
    (short : tx.body.outputs.val.length < 2 ^ 31)
    (plain : ∀ u heap a, Stage p lib H cell c r m u heap → Ends p a tx xs u heap →
      b.witnessCommitmentIndex = -1 →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 216#64, u, heap⟩ post)
    (next : ∀ u heap d k, Stage p lib H cell c r m u heap → Found p tx k d u heap →
      Chosen tx k →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 374#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 54#64, u, heap⟩ post := by
  have index : b.witnessCommitmentIndex = witnessCommitmentScan (-1) 0 tx.body.outputs.val := by
    simp only [Block.witnessCommitmentIndex, txs]
  rw [index] at plain
  have code' := stage.saved.code .checkWitnessMalleation
  have regs := stage.regs
  obtain ⟨u2, u8, u9, u18, kept⟩ := regs
  have ends' := ends
  obtain ⟨u15, u11, _, ⟨⟨shown, fixed⟩, d, ptr, object⟩, _⟩ := ends'
  have ⟨given, _, _, ⟨⟨shown', fixed'⟩, start, first, last, room, rows⟩, _, _, _, _, _⟩ := object
  obtain ⟨_, ⟨perShown, perFixed, per⟩, _⟩ := inverses.words
  simp only [BitVec.add_assoc, addLiterals] at last
  rv_run code' 114 216
  simp only [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := tx.body.outputs.val.length) (by decide) (by omega)]
  have now (w : Nat → Word) (keeps : Keeps (11 :: 15 :: 2 :: 8 :: 9 :: 18 :: untouched) w u) :
      Stage p lib H cell c r m w heap ∧ Ends p a tx xs w heap :=
    ⟨{ stage with regs := stage.regs.keep keeps (by decide) },
      (keeps 15 (by simp)).trans u15, (keeps 11 (by simp)).trans u11, ends.room, ends.rows⟩
  have single (w : Nat → Word) (keeps : Keeps (11 :: 15 :: 2 :: 8 :: 9 :: 18 :: untouched) w u)
      (none : witnessCommitmentScan (-1) 0 tx.body.outputs.val = -1) :
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 216#64, w, heap⟩ post :=
    plain w heap a (now w keeps).1 (now w keeps).2 none
  rcases outs : tx.body.outputs.val with _ | ⟨x, l⟩
  · refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    exact single _ (by rv_keeps) (by rw [outs]; rfl)
  rw [outs] at room rows short
  refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
  rv_run code' 114 216
  refine (located (c := -1) (i := 0) (n := (x :: l).length) (a := start) stage.saved.code rows
    (by simp) short ?_ ?_ ?_ ?_ ?_ ?_).bind ?_
  case refine_7 =>
    rintro ⟨_, q, _⟩ ⟨pc, same, keeps, q20⟩
    dsimp only at pc same keeps q20
    subst pc same
    have q28 : q 28 = d := by rv_fact
    have all : Keeps (11 :: 15 :: 2 :: 8 :: 9 :: 18 :: untouched) q u := by
      clear * - keeps
      rv_keeps
    have still (v : Word) : Keeps (11 :: 15 :: 2 :: 8 :: 9 :: 18 :: untouched)
        (Btcd.RiscV.put q 14 v) u := by
      clear * - all
      rv_keeps
    clear keeps
    rcases scan_place (-1) 0 (x :: l) with none | ⟨k, lt, scan, good⟩
    · rw [none] at q20
      rv_run code' 216
      exact single _ (still _) (by rw [outs]; exact none)
    · rw [scan, Nat.zero_add, BitVec.ofInt_natCast] at q20
      rv_run code' 216 374
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · exfalso
        clear * - yes lt short
        bv_omega
      refine next _ _ d k (now _ (still _)).1 ⟨?_, ?_, object⟩ ⟨?_, ?_, ?_⟩
      · rv_fact
      · rv_fact
      · rwa [outs]
      · rw [outs, scan, Nat.zero_add]
      · simpa only [outs] using good
  case refine_6 => rfl
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
