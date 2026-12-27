import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Chosen
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Ends
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Flags
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Found
import BtcLean.Impl.ISA.X86.Chain.IsCoinBase

/-!
  # The start of CheckWitnessMalleation of Core on x86-64

  Checked claims:
  * `enter`: the function accepts a block with the flag or without transactions, and
    otherwise it starts one of the two searches.
  * `flags`: the search for witness data decides the rule for a block without a commitment.
  * `outputs`: the search for the commitment gives its index.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Later Rows Since add_sub_cancel_word count_rows some_rows
  taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Chosen rule_plain rule_wanted scan_place)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u q : Nat → Word} {fs a : Word} {b : BtcLean.Block} {segwit height c : Nat}
  {post : State → Prop} {tx : Tx} {xs : List Tx} {f g : Flags}

/-- The registers survive the searches. -/
theorem Regs.keep {l : List Nat} (h : Regs r u) (keeps : Keeps l q u)
    (all : ∀ j ∈ [3, 4, 5, 48], j ∈ l) : Regs r q :=
  ⟨(keeps 3 (all 3 (by simp))).trans h.u3, (keeps 4 (all 4 (by simp))).trans h.u4,
    (keeps 5 (all 5 (by simp))).trans h.u5, by
      unfold Forward
      rw [keeps 48 (all 48 (by simp))]
      exact h.df⟩

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic| (constructor <;> x_fact))

set_option maxRecDepth 65536 in
/-- The first instructions. -/
theorem enter (site : Site p H segwit height b r m) (host : Host p lib fs)
    (code : Linked p CoreBlockAMD64.image m)
    (good : ∀ u g heap, Stage p H fs 0 r m u heap → b.WitnessMalleationChecked segwit height →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 240#64, u, g, heap, fs⟩ post)
    (plain : ∀ u g heap a tx xs, Stage p H fs 0 r m u heap → b.txs.val = tx :: xs →
      Ends p a tx xs u heap → ¬segwit ≤ height →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 265#64, u, g, heap, fs⟩ post)
    (search : ∀ u g heap a tx xs, Stage p H fs 0 r m u heap → b.txs.val = tx :: xs →
      Ends p a tx xs u heap → segwit ≤ height →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 78#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩ post := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have flagGap := site.flagGap
  have flagOwn := site.flag.own
  have flagMeans := site.flag.value
  have wanted := site.wanted
  have df := site.df
  change Owned (reads p) (writes p) 1 _ at flagOwn
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have still := fun (heap : Memory) (keep : Later (user p) m heap) => rows.frozen keep
  clear rows
  have code' := code .checkWitnessMalleation
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have later : Later (user p) m m := .refl
  have empty (none : b.txs.val = []) : b.WitnessMalleationChecked segwit height := by
    rw [rule_plain (fun _ => by rw [Block.witnessCommitmentIndex, none]), none]
    simp
  x_run code' 78 240 265
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 16728#64, 16728)] m fin ∧ Later (user p) m fin)
    ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> x_fact
  clear code' keep
  rintro fin ⟨saved, stores, later⟩
  have step0 : Since H [] [(r 4 - 16728#64, 16728)] 0 m fin :=
    .changes stores (by simpa using taken_part stackTaken (.head (by decide)))
  have step : Since H [] (ranges r) 0 m fin := step0.parts (by simpa using .inr .refl)
  have fresh := site.state.since step0 (by simpa using stateGap.mono (.head (by decide)))
  have rows := still fin later
  have code' := saved.code .checkWitnessMalleation
  have stage (w : Nat → Word) (regs : Regs r w) : Stage p H fs 0 r m w fin :=
    ⟨saved, regs, later, step, fresh⟩
  have flag : readLE fin (r 7 + 105#64) 1 = readLE m (r 7 + 105#64) 1 := by x_fact
  refine leads_branch (fun no => ?_) fun yes => ?_
  · have early : ¬segwit ≤ height := fun le => (wanted.mpr le) no
    x_run code' 240 265
    rcases txs : b.txs.val with _ | ⟨tx, xs⟩
    · refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
      x_run code' 240
      refine good _ _ fin (stage _ ?_) (empty txs)
      registers
    · rw [txs] at room rows
      refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
      refine plain _ _ fin start tx xs (stage _ ?_) txs ⟨?_, ?_, room, rows⟩ early
      · registers
      · x_fact
      · x_fact
  · have late := wanted.mp yes
    x_run code' 78 240
    refine leads_branch (fun unset => ?_) fun set => ?_
    · x_run code' 78 240
      rcases txs : b.txs.val with _ | ⟨tx, xs⟩
      · refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _) no
        refine good _ _ fin (stage _ ?_) (empty txs)
        registers
      · rw [txs] at room rows
        refine leads_branch (fun yes => absurd yes (some_rows (by decide) room)) fun _ => ?_
        refine search _ _ fin start tx xs (stage _ ?_) txs ⟨?_, ?_, room, rows⟩ late
        · registers
        · x_fact
        · x_fact
    · refine good _ _ fin (stage _ ?_)
        ((rule_wanted late).mpr (flagMeans (mt (byte_zero _).mpr set)))
      registers

/-- The search for witness data. -/
theorem flags (stage : Stage p H fs c r m u heap) (ends : Ends p a tx xs u heap)
    (txs : b.txs.val = tx :: xs) (none : segwit ≤ height → b.witnessCommitmentIndex = -1)
    (good : ∀ u g heap, Stage p H fs c r m u heap → b.WitnessMalleationChecked segwit height →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 240#64, u, g, heap, fs⟩ post)
    (bad : ∀ u g heap, Stage p H fs c r m u heap → ¬b.WitnessMalleationChecked segwit height →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 274#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 265#64, u, g, heap, fs⟩ post := by
  refine (searched stage.saved.code ends.rows ends.room ends.u0 ends.u6).bind ?_
  rw [← txs, ← rule_plain none]
  rintro ⟨_, q, g, _, _⟩ ⟨same, tls, keeps, h⟩
  dsimp only at same tls keeps h
  subst same tls
  have now : Stage p H _ c r m q _ :=
    { stage with regs := stage.regs.keep keeps (by decide) }
  rcases h with ⟨rfl, yes⟩ | ⟨rfl, no⟩
  · exact good _ _ _ now yes
  · exact bad _ _ _ now no

/-- The index is not the start value. -/
theorem index_apart {k n : Nat} (lt : k < n) (small : n < 2 ^ 31) :
    (BitVec.ofInt 32 (k : Int)) ≠ 4294967295#32 := by
  rw [BitVec.ofInt_natCast]
  intro same
  have := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat] at this
  omega

set_option maxRecDepth 65536 in
/-- The search for the commitment. -/
theorem outputs (stage : Stage p H fs c r m u heap) (ends : Ends p a tx xs u heap)
    (txs : b.txs.val = tx :: xs) (short : tx.body.outputs.val.length < 2 ^ 31)
    (plain : ∀ u g heap a, Stage p H fs c r m u heap → Ends p a tx xs u heap →
      b.witnessCommitmentIndex = -1 →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 265#64, u, g, heap, fs⟩ post)
    (next : ∀ u g heap d k, Stage p H fs c r m u heap → Found p tx k d u heap →
      Chosen tx k →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 458#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 78#64, u, g, heap, fs⟩ post := by
  have index : b.witnessCommitmentIndex = witnessCommitmentScan (-1) 0 tx.body.outputs.val := by
    simp only [Block.witnessCommitmentIndex, txs]
  rw [index] at plain
  have code' := stage.saved.code .checkWitnessMalleation
  have regs := stage.regs
  obtain ⟨u3, u4, u5, df⟩ := regs
  have ends' := ends
  obtain ⟨u0, u6, _, ⟨⟨shown, fixed⟩, d, ptr, object⟩, _⟩ := ends'
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have ⟨given, _, _, ⟨⟨shown', fixed'⟩, start, first, last, room, rows⟩, _, _, _, _, _⟩ := object
  change Shown (reads p) 8 _ at shown'
  change Fixed (writes p) _ at fixed'
  simp only [BitVec.add_assoc, addLiterals] at last
  have now (w : Nat → Word) (keeps : Keeps [0, 3, 4, 5, 6, 48] w u) :
      Stage p H fs c r m w heap ∧ Ends p a tx xs w heap :=
    ⟨{ stage with regs := stage.regs.keep keeps (by decide) },
      (keeps 0 (by simp)).trans u0, (keeps 6 (by simp)).trans u6, ends.room, ends.rows⟩
  have single (w : Nat → Word) (g : Flags) (keeps : Keeps [0, 3, 4, 5, 6, 48] w u)
      (none : witnessCommitmentScan (-1) 0 tx.body.outputs.val = -1) :
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 265#64, w, g, heap, fs⟩ post :=
    plain w g heap a (now w keeps).1 (now w keeps).2 none
  x_run code' 161 265
  simp only [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := tx.body.outputs.val.length) (by decide) (by omega)]
  rcases outs : tx.body.outputs.val with _ | ⟨x, l⟩
  · refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    exact single _ _ (by x_keeps) (by rw [outs]; rfl)
  rw [outs] at room rows short
  refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
  x_run code' 161 265
  refine (located (c := -1) (i := 0) (n := (x :: l).length) (a := start) stage.saved.code rows
    (by simp) short ?_ ?_ ?_ ?_).bind ?_
  case refine_5 =>
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, keeps, q12⟩
    dsimp only at pc same tls keeps q12
    subst pc same tls
    have q9 : q 9 = d := by x_fact
    have all : Keeps [0, 3, 4, 5, 6, 48] q u := by
      clear * - keeps
      x_keeps
    clear keeps
    rcases scan_place (-1) 0 (x :: l) with none | ⟨k, lt, scan, good⟩
    · rw [none] at q12
      x_run code' 265 458
      exact single _ _ all (by rw [outs]; exact none)
    · rw [scan, Nat.zero_add] at q12
      x_run code' 265 458
      refine leads_branch (fun yes => absurd yes (index_apart lt short)) fun _ => ?_
      refine next _ _ _ d k (now _ all).1 ⟨q9, q12, object⟩ ⟨?_, ?_, ?_⟩
      · rwa [outs]
      · rw [outs, scan, Nat.zero_add]
      · simpa only [outs] using good
  case refine_4 => rfl
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
