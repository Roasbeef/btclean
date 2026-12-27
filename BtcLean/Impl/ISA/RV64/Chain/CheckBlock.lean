import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Coinbase
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Counts
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Finish
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Size
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.TxFail

/-!
  # CheckBlock in Core on RV64

  The function decides whether a block passes the checks that need no other data. The
  condition is the rule `checkBlockRule` of the consensus model, together with the proof of
  work and the merkle root if the caller asks for them.

  Checked claims:
  * `leads_checkBlock`: the function returns true exactly if the block passes. Otherwise the
    state records the code of the first check that fails. The two flags in the block stay
    valid, so a later call may trust them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}
  {cell : Word} {params : PowParams} {b : BtcLean.Block}

namespace CheckBlock

/-- What the caller asks. Register 13 asks for the proof of work and register 14 for the merkle
root. -/
def Wanted (params : PowParams) (b : BtcLean.Block) (r : Nat → Word) : Prop :=
  (r 13 = 0#64 ∨ Work params b) ∧ (r 14 = 0#64 ∨ b.MerkleChecked) ∧ checkBlockRule.check b = true

/-- The code of the first check that fails: 4 for the header, 5 for the merkle root and 1 for the
other rules. -/
def Blamed (params : PowParams) (b : BtcLean.Block) (r : Nat → Word) (code : Word) : Prop :=
  (¬(r 13 = 0#64 ∨ Work params b) ∧ code = 4#64) ∨
    ((r 13 = 0#64 ∨ Work params b) ∧ ¬(r 14 = 0#64 ∨ b.MerkleChecked) ∧ code = 5#64) ∨
    ((r 13 = 0#64 ∨ Work params b) ∧ (r 14 = 0#64 ∨ b.MerkleChecked) ∧
      ¬checkBlockRule.check b = true ∧ code = 1#64)

/-- A block with a failed check does not pass. -/
theorem Blamed.not_wanted {code : Word} (h : Blamed params b r code) : ¬Wanted params b r := by
  rintro ⟨one, two, three⟩
  rcases h with ⟨no, _⟩ | ⟨_, no, _⟩ | ⟨_, _, no, _⟩
  · exact no one
  · exact no two
  · exact no three

/-- The number of requests. -/
def checkCost (b : BtcLean.Block) : Nat :=
  4 + (rootCost b.txs.val.length + 4) + (txCost b.txs.val + 12)

/-- The ranges that the function may change. -/
abbrev touched (r : Nat → Word) : List (Word × Nat) := (r 10 + 104#64, 1) :: early r

/-- The functions that `CheckBlock` calls and that stay outside the proof. -/
structure Cover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop extends
    CheckCover p lib H, SetCover p lib H where
  /-- The SHA-256 hasher. -/
  hasher : lib.Covers (CoreSha.library p)
  /-- The message for a bad transaction. -/
  makers : lib.Covers (makerLibrary H)

/-- The effect of `CheckBlock`. -/
def Checked (p : Permissions) (H : Heap (Data p)) (params : PowParams) (b : BtcLean.Block)
    (r : Nat → Word) (m : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  Since H [] (touched r) (checkCost b) m heap ∧
    (Flag p H (r 10 + 104#64) (Passed params b) heap ∧
      Flag p H (r 10 + 106#64) b.MerkleChecked heap) ∧
    ((Wanted params b r ∧ q 10 = 1#64 ∧ FreshState p H (r 11) heap) ∨
      ∃ code, Blamed params b r code ∧ q 10 = 0#64 ∧ RejectedState p H (r 11) code m heap)

/-- The end of the function. -/
theorem ended {u : Nat → Word} {heap : Memory} {v : Word} (site : Site p H params b r m)
    (saved : Saved p lib cell r heap) (u2 : u 2 = r 2 - 368#64) (u20 : u 20 = cell)
    (kept : Keeps [3, 4] u r) (u24 : u 24 = v)
    (checked : ∀ q : Nat → Word, q 10 = v → Checked p H params b r m q heap) :
    Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩
      (Handed H ⟨coreRV64CheckBlockBase, r, m⟩ (touched r) (Checked p H params b r m)) :=
  exit site.stack saved u2 u20 kept u24 fun q q10 q2 all =>
    handed_back site.link rfl q2 all (checked q q10).1.keeps (checked q q10)

/-- The flags are valid after steps in the ranges of the function. -/
theorem Site.valid {c : Nat} {heap : Memory} (site : Site p H params b r m)
    (step : Since H [] (ranges r) c m heap) :
    Flag p H (r 10 + 104#64) (Passed params b) heap ∧
      Flag p H (r 10 + 106#64) b.MerkleChecked heap := by
  have flags := site.flags step
  exact ⟨⟨site.passed.own, step.owned site.passed.taken, flags.1 ▸ site.passed.value⟩,
    site.rooted.own, step.owned site.rooted.taken, flags.2 ▸ site.rooted.value⟩

end CheckBlock

open CheckBlock in
/-- `CheckBlock` decides the rule. -/
theorem leads_checkBlock (host : Host p lib cell m) (code : HeaderCode p m)
    (cover : CheckBlock.Cover p lib H) (site : CheckBlock.Site p H params b r m)
    (room : ∃ k, H.room m (k + checkCost b)) :
    Leads p lib ⟨coreRV64CheckBlockBase, r, m⟩
      (Handed H ⟨coreRV64CheckBlockBase, r, m⟩ (touched r) (Checked p H params b r m)) := by
  have inner {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c m heap)
      (few : c ≤ checkCost b) : Since H [] (touched r) (checkCost b) m heap :=
    (step.parts fun q mem => ⟨q, .tail _ (.tail _ mem), .refl⟩).less few
  refine start site host code ⟨cover.heaps, cover.texts, cover.hasher⟩
    (room.imp fun k all => room_fewer (n := rootCost b.txs.val.length + 4 + (txCost b.txs.val + 12))
      (by rwa [Nat.add_assoc, ← Nat.add_assoc 4])) (fun u heap halt fresh set => ?_)
    (fun u heap halt u24 want wrong rejected => ?_) fun u heap stage wish u24 work => ?_
  · refine accepted halt.saved halt.u2 halt.u20 halt.kept fun u u2 u20 kept u24 =>
      ended site halt.saved u2 u20 kept u24 fun q q10 => ?_
    have ⟨work, root, rule⟩ := site.passed.value ((site.flags halt.step).1 ▸ set)
    exact ⟨inner halt.step (Nat.zero_le _), site.valid halt.step,
      .inl ⟨⟨.inr work, .inr root, rule⟩, q10, fresh⟩⟩
  · refine ended site halt.saved halt.u2 halt.u20 halt.kept u24 fun q q10 => ?_
    exact ⟨inner halt.step (by unfold checkCost; omega), site.valid halt.step,
      .inr ⟨_, .inl ⟨not_or.mpr ⟨want, wrong⟩, rfl⟩, q10, rejected⟩⟩
  refine rooted site cover.toCheckCover stage wish u24
    (room.imp fun k all => room_fewer (n := txCost b.txs.val + 12) (by
      rwa [Nat.add_assoc])) (fun u heap halt u24 want wrong rejected => ?_)
    fun u mid now later first stage wish u24 root => ?_
  · refine ended site halt.saved halt.u2 halt.u20 halt.kept u24 fun q q10 => ?_
    exact ⟨inner halt.step (by unfold checkCost; omega), site.valid halt.step,
      .inr ⟨_, .inr (.inl ⟨work, not_or.mpr ⟨want, wrong⟩, rfl⟩), q10, rejected⟩⟩
  have left := first.left room
  have total {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c mid heap)
      (few : c ≤ txCost b.txs.val + 12) : Since H [] (touched r) (checkCost b) m heap :=
    ((first.trans step (by simp) fun q mem => .inl ⟨q, .tail _ mem, .refl⟩).less
      (Nat.add_le_add_left few _)).parts fun q mem => ⟨q, .tail _ mem, .refl⟩
  have reject {c : Nat} {u : Nat → Word} {heap : Memory} (halt : Halted p lib H cell c r mid u heap)
      (few : c ≤ txCost b.txs.val + 12) (u24 : u 24 = 0#64)
      (rejected : RejectedState p H (r 11) 1#64 mid heap) (why : ¬checkBlockRule.check b = true) :
      Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩
        (Handed H ⟨coreRV64CheckBlockBase, r, m⟩ (touched r) (Checked p H params b r m)) := by
    refine ended site halt.saved halt.u2 halt.u20 halt.kept u24 fun q q10 => ?_
    exact ⟨total halt.step few, now.valid halt.step,
      .inr ⟨_, .inr (.inr ⟨work, root, why, rfl⟩), q10, rejected.before first⟩⟩
  have fixed {c : Nat} {u : Nat → Word} {heap : Memory} (stage : Stage p lib H cell c r mid u heap)
      (f : Fault) (few : c ≤ txCost b.txs.val + 8) (u22 : f = .counts → u 22 = r 2 - 192#64)
      (u24 : f = .size → u 24 = 0#64) (why : ¬checkBlockRule.check b = true) :
      Leads p lib ⟨f.base, u, heap⟩
        (Handed H ⟨coreRV64CheckBlockBase, r, m⟩ (touched r) (Checked p H params b r m)) :=
    stage.refuse now cover.toCheckCover f (left.imp fun k all =>
      room_fewer (n := txCost b.txs.val + 12 - (c + 4)) (by
        rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)])) u22 u24
      fun u heap halt u24 rejected => reject halt (by omega) u24 rejected why
  refine measured now stage wish u24 (fun u heap stage wish u24 wrong => ?_)
    fun u heap stage wish ends fits => ?_
  · exact fixed stage .size (Nat.zero_le _) nofun (fun _ => u24)
      fun all => wrong ((checkBlockRule_check_iff b).mp all).1
  refine coinbase now stage wish ends fits (fun u heap stage wrong => ?_)
    (fun u heap stage wrong => ?_) fun u heap stage wish ends one later => ?_
  · exact fixed stage .missing (Nat.zero_le _) nofun nofun
      fun all => wrong ((checkBlockRule_check_iff b).mp all).2.1
  · exact fixed stage .multiple (Nat.zero_le _) nofun nofun
      fun all => wrong ((checkBlockRule_check_iff b).mp all).2.2.1
  refine transactions now cover.toSetCover stage wish ends fits.1 (left.imp fun k all =>
      room_fewer (n := 12) (by rwa [Nat.zero_add, Nat.add_assoc]))
    (fun wrong tx d u heap few bad => ?_) fun each u heap stage wish u22 => ?_
  · rw [Nat.zero_add] at few
    refine (message now cover.heaps cover.makers bad (left.imp fun k all =>
      room_fewer (n := txCost b.txs.val - d) ?_)).bind ?_
    · rwa [Nat.add_assoc, show d + 12 + (txCost b.txs.val - d) = txCost b.txs.val + 12 by omega]
    rintro ⟨_, w, fin⟩ ⟨pc, saved, done⟩
    dsimp only at pc saved done
    subst pc
    exact reject ⟨saved, done.u2, done.u20, done.kept, done.later, done.step⟩ (by omega) done.u24
      done.rejected fun all => wrong ((checkBlockRule_check_iff b).mp all).2.2.2.1
  rw [Nat.zero_add] at stage
  refine counts now stage wish u22 fits (fun u heap stage u22 wrong => ?_)
    fun u heap stage wish few => ?_
  · exact fixed stage .counts (by omega) (fun _ => u22) nofun
      fun all => wrong ((checkBlockRule_check_iff b).mp all).2.2.2.2
  have rule := (checkBlockRule_check_iff b).mpr ⟨fits, one, later, each, few⟩
  refine remembered now stage wish (fun u u2 u20 kept u24 => ?_)
    fun work' root' u fin saved keep store u2 u20 kept u24 => ?_
  · exact ended site stage.saved u2 u20 kept u24 fun q q10 =>
      ⟨total stage.step (by omega), now.valid stage.step,
        .inl ⟨⟨work, root, rule⟩, q10, stage.fresh⟩⟩
  · have valid := now.valid stage.step
    have last : Since H [] [(r 10 + 104#64, 1)] 0 heap fin :=
      .changes store (by simpa using valid.1.taken)
    have flagState := site.flagState
    have copy := last.copy valid.2.taken (by simpa using by region)
    have same : readLE fin (r 10 + 106#64) 1 = readLE heap (r 10 + 106#64) 1 := by rv_fact
    refine ended site saved u2 u20 kept u24 fun q q10 =>
      ⟨(total stage.step (by omega)).trans last (by simp) (by simpa using .inl (.inl .refl)),
        ⟨⟨valid.1.own, last.owned valid.1.taken, fun _ => ⟨?_, ?_, rule⟩⟩, valid.2.own,
          last.owned valid.2.taken, same ▸ valid.2.value⟩,
        .inl ⟨⟨work, root, rule⟩, q10, stage.fresh.since last ?_⟩⟩
    · exact work.resolve_left work'
    · exact root.resolve_left root'
    · simpa using (flagState.mono_right (by region)).symm

end BtcLean.Impl.ISA.RV64.Chain
