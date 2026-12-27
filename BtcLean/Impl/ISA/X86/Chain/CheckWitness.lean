import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Compare
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Finish
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Hash

/-!
  # CheckWitnessMalleation in Core on x86-64

  Checked claims:
  * `leads_checkWitness`: the function returns true exactly if the block satisfies
    `Block.WitnessMalleationChecked`. Otherwise it records the rejection `BLOCK_MUTATED`
    in the state. The flag of the block is valid before and after the call.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Flag FreshState RejectedState Since changes_copy rootCost
  room_fewer)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Committed Fault committed_iff rule_wanted)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {b : BtcLean.Block} {fs : Word}
  {m : Memory} {r : Nat → Word} {f : Flags} {segwit height : Nat}

namespace CheckWitness

/-- The number of requests. -/
def checkCost (b : BtcLean.Block) : Nat := rootCost b.txs.val.length + 7

/-- The ranges that the function may change. -/
abbrev touched (r : Nat → Word) : List (Word × Nat) := (r 7 + 105#64, 1) :: ranges r

/-- The effect of the function. -/
def Checked (p : Permissions) (H : Heap (UserData p)) (segwit height : Nat) (b : BtcLean.Block)
    (r : Nat → Word) (m : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  Since H [] (touched r) (checkCost b) m heap ∧
    Flag (user p) H (r 7 + 105#64) (Committed b) heap ∧
    ((b.WitnessMalleationChecked segwit height ∧ q 0 = 1#64 ∧
        FreshState (user p) H (r 2) heap) ∨
      (¬b.WitnessMalleationChecked segwit height ∧ q 0 = 0#64 ∧
        RejectedState (user p) H (r 2) 5#64 m heap))

/-- The end of the function. -/
theorem ended {u : Nat → Word} {g : Flags} {heap : Memory} {v : Word} (host : Host p lib fs)
    (site : Site p H segwit height b r m) (saved : InsertSaved p fs r m heap)
    (u4 : u 4 = r 4 - 328#64) (df : Forward u) (u0 : u 0 = v)
    (checked : ∀ q : Nat → Word, q 0 = v → Checked p H segwit height b r m q heap) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 402#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩ (touched r)
        (Checked p H segwit height b r m)) :=
  leave host site saved u4 u0 df fun q _ q0 q4 all df =>
    have done := checked q q0
    handed_back rfl q4 all df done.1.keeps done

/-- The flag is valid after steps in the ranges of the function. -/
theorem Site.valid {c : Nat} {heap : Memory} (site : Site p H segwit height b r m)
    (step : Since H [] (ranges r) c m heap) :
    Flag (user p) H (r 7 + 105#64) (Committed b) heap := by
  have gap := site.flagGap
  have copy := step.copy site.flag.taken (by simpa using ⟨site.flagState, by region⟩)
  have same : readLE heap (r 7 + 105#64) 1 = readLE m (r 7 + 105#64) 1 := by x_fact
  exact ⟨site.flag.own, step.owned site.flag.taken, same ▸ site.flag.value⟩

end CheckWitness

open CheckWitness in
/-- `CheckWitnessMalleation` decides `Block.WitnessMalleationChecked`. -/
theorem leads_checkWitness (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (hasher : Linked p hasherImage m) (cover : WitnessCover p lib H)
    (site : CheckWitness.Site p H segwit height b r m)
    (room : ∃ k, H.room m (k + CheckWitness.checkCost b)) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩ (CheckWitness.touched r)
        (CheckWitness.Checked p H segwit height b r m)) := by
  have inner {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c m heap)
      (few : c ≤ checkCost b) : Since H [] (touched r) (checkCost b) m heap :=
    (step.parts fun q mem => ⟨q, .tail _ mem, .refl⟩).less few
  have accept {c : Nat} {u : Nat → Word} {g : Flags} {heap : Memory}
      (stage : Stage p H fs c r m u heap) (few : c ≤ checkCost b)
      (rule : b.WitnessMalleationChecked segwit height) :
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 240#64, u, g, heap, fs⟩
        (Handed H ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩ (touched r)
          (Checked p H segwit height b r m)) :=
    accepted stage fun u g halt fresh => ended host site halt.saved halt.u4 halt.df halt.u0
      fun q q0 => ⟨inner halt.step few, site.valid halt.step, .inl ⟨rule, q0, fresh⟩⟩
  have reject {c : Nat} {u : Nat → Word} {g : Flags} {heap : Memory}
      (stage : Stage p H fs c r m u heap) (fault : Fault) (few : c + 7 ≤ checkCost b)
      (rule : ¬b.WitnessMalleationChecked segwit height) :
      Leads p lib ⟨faultBase fault, u, g, heap, fs⟩
        (Handed H ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩ (touched r)
          (Checked p H segwit height b r m)) :=
    stage.refuse site host cover fault
      (room.imp fun k all => room_fewer (n := checkCost b - (c + 7)) (by
        rwa [Nat.add_assoc, Nat.add_sub_cancel' few]))
      fun u g heap halt rejected => ended host site halt.saved halt.u4 halt.df halt.u0
        fun q q0 => ⟨inner halt.step few, site.valid halt.step, .inr ⟨rule, q0, rejected⟩⟩
  have flagged {u : Nat → Word} {g : Flags} {heap : Memory} {a : Word} {tx : Tx} {xs : List Tx}
      (stage : Stage p H fs 0 r m u heap) (txs : b.txs.val = tx :: xs)
      (ends : Ends p a tx xs u heap) (none : segwit ≤ height → b.witnessCommitmentIndex = -1) :
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 265#64, u, g, heap, fs⟩
        (Handed H ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩ (touched r)
          (Checked p H segwit height b r m)) :=
    flags stage ends txs none (fun _ _ _ stage rule => accept stage (Nat.zero_le _) rule)
      fun _ _ _ stage rule => reject stage .unexpected (by unfold checkCost; omega) rule
  refine enter site host code (fun u g heap stage rule => accept stage (Nat.zero_le _) rule)
    (fun u g heap a tx xs stage txs ends none => flagged stage txs ends (absurd · none))
    fun u g heap a tx xs stage txs ends want => ?_
  have spends : tx.body.inputs.val ≠ [] := site.spends tx (by simp [txs])
  have short := site.short tx (by simp [txs])
  refine outputs stage ends txs short
    (fun u g heap a stage ends none => flagged stage txs ends fun _ => none)
    fun u g heap d k stage found chosen => ?_
  have rule := (rule_wanted (b := b) want).trans
    (committed_iff txs chosen.lt chosen.scan chosen.good spends)
  refine nonce stage found spends (fun u g heap stage wrong => ?_)
    fun u g heap e v stage u12 u13 item => ?_
  · exact reject stage .nonce (by unfold checkCost; omega) fun ok =>
      have ⟨v, only, _⟩ := rule.mp ok
      wrong v only
  have only (w : Bytes 32) (one : tx.inputWitness 0 = [w.val]) : w = v :=
    Subtype.ext (by simpa using one.symm.trans item.only)
  refine rooted site host cover.toMerkleCover stage (chosen.lt.trans short) u12 u13 item
    (by simp [txs]) (room.imp fun k all => room_fewer (n := 7) (by
      rwa [Nat.zero_add]))
    fun u g heap stage u12 u13 item u15 u14 root => ?_
  rw [Nat.zero_add] at stage
  refine from_there (hashed host stage.saved.code (hasher.frozen stage.later) cover.hasher
    site.stack stage.regs.df root item stage.regs.u4 u13 u14 u15) ?_
  rintro w g fin ⟨stores, frozen, hash, keeps, w4, df⟩
  have stack := site.stack
  have ⟨step, fresh⟩ := stage.store site.stackTaken site.stateGap stores (by simpa using by region)
  have now : Stage p H fs (rootCost b.txs.val.length) r m w fin :=
    ⟨stage.saved.copied host frozen (changes_copy stores (by simpa using by region)),
      ⟨(keeps 3 (by simp)).trans stage.regs.u3, w4, (keeps 5 (by simp)).trans stage.regs.u5, df⟩,
      stage.later.trans frozen, step, fresh⟩
  refine compared site now txs chosen.lt rfl chosen.good ((keeps 12 (by simp)).trans u12) hash
    (fun u g stage wrong => ?_) fun u g stage right => ?_
  · refine reject stage .mismatch (Nat.le_refl _) fun ok => ?_
    obtain ⟨w, one, same⟩ := rule.mp ok
    exact wrong (only w one ▸ same)
  have ok := rule.mpr ⟨v, item.only, right⟩
  refine remembered site host stage fun u g fin saved keep store set u4 df u0 => ?_
  have last : Since H [] [(r 7 + 105#64, 1)] 0 _ fin :=
    .changes store (by simpa using stage.step.owned site.flag.taken)
  refine ended host site saved u4 df u0 fun q q0 =>
    ⟨((inner stage.step (Nat.le_refl _ |>.trans (by unfold checkCost; omega))).trans last (by simp)
      (by simpa using .inl (.inl .refl))),
      ⟨site.flag.own, last.owned (stage.step.owned site.flag.taken),
        fun _ => (rule_wanted want).mp ok⟩,
      .inl ⟨ok, q0, stage.fresh.since last ?_⟩⟩
  simpa using site.flagState.symm

end BtcLean.Impl.ISA.X86.Chain
