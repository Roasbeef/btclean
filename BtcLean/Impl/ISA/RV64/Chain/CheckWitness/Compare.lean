import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Hash
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.WitnessLeaves

/-!
  # The comparison of the commitment in CheckWitnessMalleation of Core on RV64

  Checked claims:
  * `rooted`: the code computes the witness root.
  * `compared`: the code compares the hash with the bytes in the output.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell d e : Word} {tx : Tx} {c k segwit height : Nat} {v : Bytes 32}
  {b : BtcLean.Block} {post : State → Prop} {h : Hash256}

/-- The effect of a merkle function without a place for the flag. -/
theorem without_flag {S : Word × Nat} {R : Word} {n : Nat} {xs : List Hash256}
    (done : Finished H S R 0#64 n xs m heap) : Since H [] [(R, 32), S] (rootCost n) m heap := by
  have size : flagSize 0#64 = 0 := rfl
  refine ⟨done.keeps.parts ?_, fun x own _ => done.used x own,
    fun a k pos nonzero live _ => done.blocks a k pos nonzero live, fun k all => done.room k ?_⟩
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, forall_eq_or_imp, forall_eq, size]
    exact ⟨.inl .refl, .inl fun _ hit => absurd hit (Nat.not_lt_zero _), .inr .refl⟩
  · rwa [rootCost, ← Nat.add_assoc] at all

set_option maxRecDepth 65536 in
/-- The witness root. -/
theorem rooted (site : Site p H segwit height b r m) (cover : RootCover p lib H)
    (stage : Stage p lib H cell c r m u heap) (u20 : u 20 = BitVec.ofNat 64 k)
    (u19 : u 19 = e) (item : Item p tx e v heap) (some : 0 < b.txs.val.length)
    (room : ∃ j, H.room m (j + (c + rootCost b.txs.val.length)))
    (next : ∀ u heap, Stage p lib H cell (c + rootCost b.txs.val.length) r m u heap →
      u 20 = BitVec.ofNat 64 k → u 19 = e → Item p tx e v heap → u 22 = r 2 - 304#64 →
      Spells (r 2 - 304#64) b.witnessRoot.bytes heap →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 502#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 486#64, u, heap⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have txs := site.txs.frozen stage.later
  obtain ⟨saved, ⟨u2, u8, u9, u18, kept⟩, later, first, fresh⟩ := stage
  have code := saved.code
  have code' := code .checkWitnessMalleation
  have host := saved.host
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have place (w : Nat → Word) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 304#64)
      (w10 : w 10 = r 2 - 304#64) (w11 : w 11 = r 10) (w12 : w 12 = 0#64) :
      BlockSite p H 4480 b.txs.val w heap := by
    have low : r 2 - 304#64 - BitVec.ofNat 64 4480 = r 2 - 4784#64 := by
      rw [BitVec.sub_sub]
      rfl
    refine ⟨w1, ?_, ?_, by rwa [w11], site.few, ?_⟩
    · rw [w2, low]
      region
    · rw [w2, low, w10, w12]
      exact ⟨taken_part stackTaken (show Part (r 2 - 4784#64, 4480) _ by region), by region,
        taken_part stackTaken (by region), by region, .inl rfl⟩
    · obtain ⟨j, all⟩ := first.left room
      exact ⟨j, by rwa [rootCost, ← Nat.add_assoc] at all⟩
  rv_run code'
  rv_heap (leads_witnessMerkleRoot (cell := cell) host code cover (place _ ?_ ?_ ?_ ?_ ?_) some)
    with q out same keeps ⟨q10, done⟩
  rw [show r 2 - 304#64 - 4480#64 = r 2 - 4784#64 by bv_omega,
    show r 2 + 18446744073709551312#64 = r 2 - 304#64 by bv_omega] at done
  have root := done.root
  have step := without_flag done
  have saved := saved.copied (by assumption) (by assumption)
    (step.copy (taken_part stackTaken (by region)) (by simpa using ⟨by region, by region⟩))
    (fixed_copy same guardFixed)
  have fresh := fresh.since step (by simpa using ⟨by region, by region⟩)
  rw [computeMerkleRoot_fst, computeRoot_eq_root] at root
  refine next _ out ⟨saved, ?_, by assumption, first.trans step (by simp) ?_, fresh⟩
    ?_ ?_ item ?_ root
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · simpa using ⟨.inl (.inr (by region)), .inl (.inr (by region))⟩
  all_goals rv_fact

/-- The comparison of 32 bytes. -/
theorem slice_equal {a t : Word} {s : List UInt8} (one : Spells a h.bytes heap)
    (two : Spells t s heap) (long : 38 ≤ s.length) :
    Copy heap heap a (t + 6#64) 32 ↔ h.val = (s.drop 6).take 32 := by
  have size : h.bytes.length = 32 := h.length_val
  have at_ (i : Nat) : t + 6#64 + BitVec.ofNat 64 i = t + BitVec.ofNat 64 (6 + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have other : ((s.drop 6).take 32).length = 32 := by simp; omega
  constructor
  · intro same
    refine List.ext_getElem (size.trans other.symm) fun i lt lt' => ?_
    have byte := same i (size ▸ lt)
    rw [at_, two (6 + i) (by omega)] at byte
    have := (one i lt).symm.trans byte
    rw [UInt8.toBitVec_inj] at this
    simpa using this
  · intro eq i lt
    rw [at_, two (6 + i) (by omega)]
    refine (one i (size ▸ lt)).trans ?_
    simp only [Hash256.bytes, eq]
    simp

/-- The offset of an output. -/
theorem output_offset : (BitVec.ofNat 64 k <<< 2 + BitVec.ofNat 64 k) <<< 3 =
    BitVec.ofNat 64 (40 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The comparison. -/
theorem compared {xs : List Tx} {x : TxOut} (site : Site p H segwit height b r m)
    (cover : RootCover p lib H) (stage : Stage p lib H cell c r m u heap)
    (txs : b.txs.val = tx :: xs) (lt : k < tx.body.outputs.val.length)
    (chosen : tx.body.outputs.val[k] = x) (passes : x.isCoreWitnessCommitment = true)
    (u20 : u 20 = BitVec.ofNat 64 k) (u22 : u 22 = r 2 - 304#64)
    (hash : Spells (r 2 - 304#64) h.bytes heap)
    (bad : ∀ u heap, Stage p lib H cell c r m u heap →
      h.val ≠ (x.scriptPubKey.code.val.drop 6).take 32 →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 676#64, u, heap⟩ post)
    (good : ∀ u heap, Stage p lib H cell c r m u heap →
      h.val = (x.scriptPubKey.code.val.drop 6).take 32 →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 754#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 628#64, u, heap⟩ post := by
  have stack := site.stack
  have stateGap := site.stateGap
  have vector := site.txs.frozen stage.later
  rw [txs] at vector
  obtain ⟨⟨shown, fixed⟩, a, first, _, _, ⟨⟨shown1, fixed1⟩, d, ptr, object⟩, _⟩ := vector
  obtain ⟨⟨shown2, fixed2⟩, _, _, ⟨_, start, first2, _, room, rows⟩, _, _, _, _, _⟩ := object
  have row := rows.at lt
  rw [chosen] at row
  obtain ⟨o, at_⟩ : ∃ o, start + BitVec.ofNat 64 (40 * k) = o := ⟨_, rfl⟩
  rw [at_] at row
  obtain ⟨⟨shown3, fixed3⟩, _, script⟩ := row
  have fits := script.small
  obtain ⟨t, text, place⟩ := script.place
  have long : 38 ≤ x.scriptPubKey.code.val.length := by
    unfold TxOut.isCoreWitnessCommitment at passes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at passes
    exact passes.1.1.1.1.1.1
  have equal := slice_equal hash text.same long
  obtain ⟨saved, ⟨u2, u8, u9, u18, kept⟩, later, step, fresh⟩ := stage
  have code := saved.code
  have code' := code .checkWitnessMalleation
  have host := saved.host
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  rcases place with ⟨_, short, _⟩ | ⟨size, ptr3⟩
  · omega
  simp only [BitVec.add_assoc, addLiterals] at size
  rv_run code' 646
  rw [output_offset, BitVec.add_comm (BitVec.ofNat 64 (40 * k)), at_]
  rv_run code'
  refine leads_branch (fun no => ?_) fun _ => ?_
  · exact absurd ((size_long fits).mp (Nat.le_trans no (by decide : 28 ≤ 66))) (by omega)
  rv_run code'
  have source : Shown p.readable 1 (t + 6#64, 32) :=
    shown_slice text.given.shown (o := 6) (by omega)
  have sourceFixed : Fixed p.writable (t + 6#64, 32) :=
    text.given.fixed.part (part_slice (o := 6) (by omega))
  rv_call (leads_equalBytes (n := 32) (al := 1) (be := 1) cover.compare) with q fin changes
    ⟨zero, _⟩
  rw [show r 2 + 18446744073709551312#64 = r 2 - 304#64 by bv_omega, equal] at zero
  have taken := step.owned site.stackTaken
  have last : Since H [] [(r 2 - 304#64 - 4096#64, 4096)] 0 heap fin :=
    .changes changes (by simpa using taken_part taken (by region))
  have now (w : Nat → Word) (regs : Regs cell r w) : Stage p lib H cell c r m w fin := by
    refine ⟨saved.copied (by assumption) (by assumption)
      (changes_copy changes (by simpa using by region))
      (changes_copy changes (by simpa using by region)), regs, by assumption,
      step.trans last (by simp) ?_, fresh.since last (by simpa using by region)⟩
    simpa using .inl (.inr (by region))
  have regs : Regs cell r q := by
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  rv_run code' 676 754
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact good _ _ (now _ regs) (zero.mp yes)
  · exact bad _ _ (now _ regs) (mt zero.mpr no)

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
