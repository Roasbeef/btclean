import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Compare
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Finish

/-!
  # CheckWitnessMalleation in Core on RV64

  Checked claims:
  * `leads_checkWitness`: the function returns true exactly if the block satisfies
    `Block.WitnessMalleationChecked`. Otherwise it records the rejection `BLOCK_MUTATED`
    in the state. The flag of the block is valid before and after the call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {b : BtcLean.Block}
  {m : Memory} {r : Nat → Word} {cell : Word} {segwit height : Nat}

namespace CheckWitness

/-- The functions that `CheckWitnessMalleation` calls and that stay outside the proof. -/
structure Cover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop extends
    RootCover p lib H, RejectCover p lib H where
  /-- The SHA-256 hasher. -/
  hasher : lib.Covers (CoreSha.library p)

/-- The number of requests. -/
def checkCost (b : BtcLean.Block) : Nat := rootCost b.txs.val.length + 7

/-- The ranges that the function may change. -/
abbrev touched (r : Nat → Word) : List (Word × Nat) := (r 10 + 105#64, 1) :: ranges r

/-- The effect of the function. -/
def Checked (p : Permissions) (H : Heap (Data p)) (segwit height : Nat) (b : BtcLean.Block)
    (r : Nat → Word) (m : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  Since H [] (touched r) (checkCost b) m heap ∧ Flag p H (r 10 + 105#64) (Committed b) heap ∧
    ((b.WitnessMalleationChecked segwit height ∧ q 10 = 1#64 ∧ FreshState p H (r 12) heap) ∨
      (¬b.WitnessMalleationChecked segwit height ∧ q 10 = 0#64 ∧
        RejectedState p H (r 12) 5#64 m heap))

/-- The end of the function. -/
theorem ended {u : Nat → Word} {heap : Memory} {v : Word} (site : Site p H segwit height b r m)
    (saved : Saved p lib cell r heap) (u2 : u 2 = r 2 - 304#64) (u18 : u 18 = cell)
    (kept : Keeps untouched u r) (u8 : u 8 = v)
    (checked : ∀ q : Nat → Word, q 10 = v → Checked p H segwit height b r m q heap) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 332#64, u, heap⟩
      (Handed H ⟨coreRV64CheckWitnessMalleationBase, r, m⟩ (touched r)
        (Checked p H segwit height b r m)) :=
  exit site.stack saved u2 u18 kept u8 fun q q10 q2 all =>
    handed_back site.link rfl q2 all (checked q q10).1.keeps (checked q q10)

/-- The flag is valid after steps in the ranges of the function. -/
theorem Site.valid {c : Nat} {heap : Memory} (site : Site p H segwit height b r m)
    (step : Since H [] (ranges r) c m heap) :
    Flag p H (r 10 + 105#64) (Committed b) heap := by
  have copy := step.copy site.flag.taken (by simpa using ⟨site.flagState, site.flagGap⟩)
  have same : readLE heap (r 10 + 105#64) 1 = readLE m (r 10 + 105#64) 1 := by rv_fact
  exact ⟨site.flag.own, step.owned site.flag.taken, same ▸ site.flag.value⟩

end CheckWitness

open CheckWitness in
/-- `CheckWitnessMalleation` decides `Block.WitnessMalleationChecked`. -/
theorem leads_checkWitness (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (hasher : Linked p hasherImage m) (cover : CheckWitness.Cover p lib H)
    (site : CheckWitness.Site p H segwit height b r m)
    (room : ∃ k, H.room m (k + CheckWitness.checkCost b)) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase, r, m⟩
      (Handed H ⟨coreRV64CheckWitnessMalleationBase, r, m⟩ (CheckWitness.touched r)
        (CheckWitness.Checked p H segwit height b r m)) := by
  have inner {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c m heap)
      (few : c ≤ checkCost b) : Since H [] (touched r) (checkCost b) m heap :=
    (step.parts fun q mem => ⟨q, .tail _ mem, .refl⟩).less few
  have accept {c : Nat} {u : Nat → Word} {heap : Memory} (stage : Stage p lib H cell c r m u heap)
      (few : c ≤ checkCost b) (rule : b.WitnessMalleationChecked segwit height) :
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 206#64, u, heap⟩
        (Handed H ⟨coreRV64CheckWitnessMalleationBase, r, m⟩ (touched r)
          (Checked p H segwit height b r m)) :=
    accepted stage fun u halt fresh u8 => ended site halt.saved halt.u2 halt.u18 halt.kept u8
      fun q q10 => ⟨inner halt.step few, site.valid halt.step, .inl ⟨rule, q10, fresh⟩⟩
  have reject {c : Nat} {u : Nat → Word} {heap : Memory} (stage : Stage p lib H cell c r m u heap)
      (f : Fault) (few : c + 7 ≤ checkCost b)
      (rule : ¬b.WitnessMalleationChecked segwit height) :
      Leads p lib ⟨f.base, u, heap⟩
        (Handed H ⟨coreRV64CheckWitnessMalleationBase, r, m⟩ (touched r)
          (Checked p H segwit height b r m)) :=
    stage.refuse site cover.toRejectCover f
      (room.imp fun k all => room_fewer (n := checkCost b - (c + 7)) (by
        rwa [Nat.add_assoc, Nat.add_sub_cancel' few]))
      fun u heap halt u8 rejected => ended site halt.saved halt.u2 halt.u18 halt.kept u8
        fun q q10 => ⟨inner halt.step few, site.valid halt.step, .inr ⟨rule, q10, rejected⟩⟩
  have flagged {u : Nat → Word} {heap : Memory} {a : Word} {tx : Tx} {xs : List Tx}
      (stage : Stage p lib H cell 0 r m u heap) (txs : b.txs.val = tx :: xs)
      (ends : Ends p a tx xs u heap) (none : segwit ≤ height → b.witnessCommitmentIndex = -1) :
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 216#64, u, heap⟩
        (Handed H ⟨coreRV64CheckWitnessMalleationBase, r, m⟩ (touched r)
          (Checked p H segwit height b r m)) :=
    flags stage ends txs none (fun _ _ stage rule => accept stage (Nat.zero_le _) rule)
      fun _ _ stage rule => reject stage .unexpected (by unfold checkCost; omega) rule
  refine enter site host code (fun u heap stage rule => accept stage (Nat.zero_le _) rule)
    (fun u heap a tx xs stage txs ends none => flagged stage txs ends (absurd · none))
    fun u heap a tx xs stage txs ends want => ?_
  have spends : tx.body.inputs.val ≠ [] := site.spends tx (by simp [txs])
  refine outputs stage ends txs (site.inverses.frozen stage.later) (site.short tx (by simp [txs]))
    (fun u heap a stage ends none => flagged stage txs ends fun _ => none)
    fun u heap d k stage found chosen => ?_
  have rule := (rule_wanted (b := b) want).trans
    (committed_iff txs chosen.lt chosen.scan chosen.good spends)
  refine nonce stage found spends (fun u heap stage wrong => ?_)
    fun u heap e v stage u20 u19 item => ?_
  · exact reject stage .nonce (by unfold checkCost; omega) fun ok =>
      have ⟨v, only, _⟩ := rule.mp ok
      wrong v only
  have only (w : Bytes 32) (one : tx.inputWitness 0 = [w.val]) : w = v :=
    Subtype.ext (by simpa using one.symm.trans item.only)
  refine rooted site cover.toRootCover stage u20 u19 item (by simp [txs])
    (room.imp fun k all => room_fewer (n := 7) (by
      rwa [Nat.zero_add]))
    fun u heap stage u20 u19 item u22 root => ?_
  rw [Nat.zero_add] at stage
  refine (hashed stage.saved.host stage.saved.code (hasher.frozen stage.later) cover.hasher
    site.stack root item stage.regs.u2 u19 u22).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, stores, frozen, hash, keeps⟩
  dsimp only at pc stores frozen hash keeps
  subst pc
  have stack := site.stack
  have ⟨step, fresh⟩ := stage.store site.stackTaken site.stateGap stores (by simpa using by region)
  have old := stage.saved.host
  have now : Stage p lib H cell (rootCost b.txs.val.length) r m w fin :=
    ⟨stage.saved.copied (old.frozen frozen) (stage.saved.code.frozen frozen)
        (changes_copy stores (by simpa using by region)) (fixed_copy frozen old.guardFixed),
      stage.regs.keep keeps (by decide), stage.later.trans frozen, step, fresh⟩
  refine compared site cover.toRootCover now txs chosen.lt rfl chosen.good
    ((keeps 20 (by simp)).trans u20) ((keeps 22 (by simp)).trans u22) hash
    (fun u heap stage wrong => ?_) fun u heap stage right => ?_
  · refine reject stage .mismatch (Nat.le_refl _) fun ok => ?_
    obtain ⟨w, one, same⟩ := rule.mp ok
    exact wrong (only w one ▸ same)
  have ok := rule.mpr ⟨v, item.only, right⟩
  refine remembered site stage fun u fin saved keep store set u2 u18 kept u8 => ?_
  have last : Since H [] [(r 10 + 105#64, 1)] 0 heap fin :=
    .changes store (by simpa using stage.step.owned site.flag.taken)
  refine ended site saved u2 u18 kept u8 fun q q10 =>
    ⟨((inner stage.step (Nat.le_refl _ |>.trans (by unfold checkCost; omega))).trans last (by simp)
      (by simpa using .inl (.inl .refl))),
      ⟨site.flag.own, last.owned (stage.step.owned site.flag.taken),
        fun _ => (rule_wanted want).mp ok⟩,
      .inl ⟨ok, q10, stage.fresh.since last ?_⟩⟩
  simpa using site.flagState.symm

end BtcLean.Impl.ISA.RV64.Chain
