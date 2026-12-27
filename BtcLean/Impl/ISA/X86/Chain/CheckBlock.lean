import BtcLean.Impl.ISA.X86.Chain.CheckBlock.BlockCover
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Coinbase
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Counts
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Dropped
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Finish
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Size

/-!
  # CheckBlock in Core on x86-64

  The function decides whether a block passes the checks that need no other data. The
  condition is the rule `checkBlockRule` of the consensus model, together with the proof of
  work and the merkle root if the caller asks for them.

  Checked claims:
  * `leads_checkBlock`: the function returns true exactly if the block passes. Otherwise the
    state records the code of the first check that fails. The two flags in the block stay
    valid, so a later call may trust them.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Flag FreshState RejectedState Since rootCost room_fewer
  taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Fault Passed Work txCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m : Memory} {r : Nat → Word}
  {fs : Word} {params : PowParams} {b : BtcLean.Block} {f : Flags}

namespace CheckBlock

/-- What the caller asks. The low byte of RCX asks for the proof of work and the low byte of R8
for the merkle root. -/
def Wanted (params : PowParams) (b : BtcLean.Block) (r : Nat → Word) : Prop :=
  ((r 1).setWidth 8 = 0#8 ∨ Work params b) ∧ ((r 8).setWidth 8 = 0#8 ∨ b.MerkleChecked) ∧
    checkBlockRule.check b = true

/-- The code of the first check that fails: 4 for the header, 5 for the merkle root and 1 for the
other rules. -/
def Blamed (params : PowParams) (b : BtcLean.Block) (r : Nat → Word) (code : Word) : Prop :=
  (¬((r 1).setWidth 8 = 0#8 ∨ Work params b) ∧ code = 4#64) ∨
    (((r 1).setWidth 8 = 0#8 ∨ Work params b) ∧ ¬((r 8).setWidth 8 = 0#8 ∨ b.MerkleChecked) ∧
      code = 5#64) ∨
    (((r 1).setWidth 8 = 0#8 ∨ Work params b) ∧ ((r 8).setWidth 8 = 0#8 ∨ b.MerkleChecked) ∧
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
abbrev touched (r : Nat → Word) : List (Word × Nat) := (r 7 + 104#64, 1) :: early r

/-- The effect of `CheckBlock`. -/
def Checked (p : Permissions) (H : Heap (UserData p)) (params : PowParams) (b : BtcLean.Block)
    (r : Nat → Word) (m : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  Since H [] (touched r) (checkCost b) m heap ∧
    (Flag (user p) H (r 7 + 104#64) (Passed params b) heap ∧
      Flag (user p) H (r 7 + 106#64) b.MerkleChecked heap) ∧
    ((Wanted params b r ∧ q 0 = 1#64 ∧ FreshState (user p) H (r 6) heap) ∨
      ∃ code, Blamed params b r code ∧ q 0 = 0#64 ∧
        RejectedState (user p) H (r 6) code m heap)

/-- The end of the function. -/
theorem ended {u : Nat → Word} {g : Flags} {heap : Memory} {v : Word} (host : Host p lib fs)
    (site : Site p H params b r m) (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 344#64)
    (df : Forward u) (u14 : u 14 = v) (small : (v.setWidth 32).setWidth 64 = v)
    (checked : ∀ q : Nat → Word, q 0 = v → Checked p H params b r m q heap) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩ (touched r) (Checked p H params b r m)) :=
  leave host site saved u4 u14 df fun q _ q0 q4 all df =>
    have done := checked q (q0.trans small)
    handed_back rfl q4 all df done.1.keeps done

/-- The flags are valid after steps in the ranges of the function. -/
theorem Site.valid {c : Nat} {heap : Memory} (site : Site p H params b r m)
    (step : Since H [] (ranges r) c m heap) :
    Flag (user p) H (r 7 + 104#64) (Passed params b) heap ∧
      Flag (user p) H (r 7 + 106#64) b.MerkleChecked heap := by
  have flags := site.flags step
  exact ⟨⟨site.passed.own, step.owned site.passed.taken, flags.1 ▸ site.passed.value⟩,
    site.rooted.own, step.owned site.rooted.taken, flags.2 ▸ site.rooted.value⟩

/-- The return address stays the same while the function changes its ranges. -/
theorem Site.home {c : Nat} {heap : Memory} (site : Site p H params b r m)
    (step : Since H [] (early r) c m heap) : readLE heap (r 4) 8 = readLE m (r 4) 8 := by
  have flagGap := site.flagGap
  have stateGap := site.stateGap
  have copy := step.copy (taken_part site.stackTaken (show Part (r 4, 8) _ by region)) (by
    simpa using ⟨by region, (stateGap.mono (by region)).symm, by region⟩)
  x_fact

end CheckBlock

open CheckBlock in
/-- `CheckBlock` decides the rule. -/
theorem leads_checkBlock (host : Host p lib fs) (code : HeaderCode p m)
    (cover : BlockCover p lib H) (site : CheckBlock.Site p H params b r m)
    (room : ∃ k, H.room m (k + checkCost b)) :
    Leads p lib ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩ (touched r) (Checked p H params b r m)) := by
  have inner {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c m heap)
      (few : c ≤ checkCost b) : Since H [] (touched r) (checkCost b) m heap :=
    (step.parts fun q mem => ⟨q, .tail _ (.tail _ mem), .refl⟩).less few
  refine start site host code ⟨cover.heaps, cover.texts, cover.hasher⟩
    (room.imp fun k all => room_fewer (n := rootCost b.txs.val.length + 4 + (txCost b.txs.val + 12))
      (by rwa [Nat.add_assoc, ← Nat.add_assoc 4])) (fun u g heap halt fresh set => ?_)
    (fun u g heap halt want wrong rejected => ?_) fun u g heap stage wish u3 u14 work => ?_
  · refine ended host site halt.saved halt.u4 halt.df halt.u14 (by decide) fun q q0 => ?_
    have ⟨work, root, rule⟩ := site.passed.value ((site.flags halt.step).1 ▸ set)
    exact ⟨inner halt.step (Nat.zero_le _), site.valid halt.step,
      .inl ⟨⟨.inr work, .inr root, rule⟩, q0, fresh⟩⟩
  · refine ended host site halt.saved halt.u4 halt.df halt.u14 (by decide) fun q q0 => ?_
    exact ⟨inner halt.step (by unfold checkCost; omega), site.valid halt.step,
      .inr ⟨_, .inl ⟨not_or.mpr ⟨want, wrong⟩, rfl⟩, q0, rejected⟩⟩
  refine rooted site host cover.toRootCheckCover stage wish u3 u14
    (room.imp fun k all => room_fewer (n := txCost b.txs.val + 12) (by
      rwa [Nat.add_assoc])) (fun u g heap halt want wrong rejected => ?_)
    fun u g mid now later first stage wish u3 u14 root => ?_
  · refine ended host site halt.saved halt.u4 halt.df halt.u14 (by decide) fun q q0 => ?_
    exact ⟨inner halt.step (by unfold checkCost; omega), site.valid halt.step,
      .inr ⟨_, .inr (.inl ⟨work, not_or.mpr ⟨want, wrong⟩, rfl⟩), q0, rejected⟩⟩
  have left := first.left room
  have total {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c mid heap)
      (few : c ≤ txCost b.txs.val + 12) : Since H [] (touched r) (checkCost b) m heap :=
    ((first.trans step (by simp) fun q mem => .inl ⟨q, .tail _ mem, .refl⟩).less
      (Nat.add_le_add_left few _)).parts fun q mem => ⟨q, .tail _ mem, .refl⟩
  have before {heap : Memory} (saved : InsertSaved p fs r mid heap) : InsertSaved p fs r m heap :=
    { saved with link := saved.link.trans (site.home first) }
  have reject {c : Nat} {u : Nat → Word} {g : Flags} {heap : Memory}
      (saved : InsertSaved p fs r mid heap) (halt : Refused p H c (ranges r) r mid u heap)
      (few : c ≤ txCost b.txs.val + 12) (why : ¬checkBlockRule.check b = true) :
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩
        (Handed H ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩ (touched r)
          (Checked p H params b r m)) := by
    refine ended host site (before saved) halt.u4 halt.df halt.u14 (by decide) fun q q0 => ?_
    exact ⟨total halt.step few, now.valid halt.step,
      .inr ⟨_, .inr (.inr ⟨work, root, why, rfl⟩), q0, halt.rejected.before first⟩⟩
  have fixed {c : Nat} {u : Nat → Word} {g : Flags} {heap : Memory}
      (stage : Stage p H fs c r mid u heap) (f' : Fault) (few : c ≤ txCost b.txs.val + 8)
      (spot : f' = .counts → readLE heap (r 4 - 344#64) 8 = r 4 - 136#64)
      (u14 : f' = .size → u 14 = 0#64) (why : ¬checkBlockRule.check b = true) :
      Leads p lib ⟨CheckBlock.faultBase f', u, g, heap, fs⟩
        (Handed H ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩ (touched r)
          (Checked p H params b r m)) :=
    stage.refuse host now cover.toRootCheckCover f' (left.imp fun k all =>
      room_fewer (n := txCost b.txs.val + 12 - (c + 4)) (by
        rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)])) spot u14
      fun u g heap saved halt => reject saved halt (by omega) why
  refine measured now host stage wish u3 u14 (fun u g heap stage wish u14 wrong => ?_)
    fun u g heap sum fits => ?_
  · exact fixed stage .size (Nat.zero_le _) nofun (fun _ => u14)
      fun all => wrong ((checkBlockRule_check_iff b).mp all).1
  refine coinbase now host sum fits (fun u g heap stage wrong => ?_)
    (fun u g heap stage wrong => ?_) fun u g heap sum one later => ?_
  · exact fixed stage .missing (Nat.zero_le _) nofun nofun
      fun all => wrong ((checkBlockRule_check_iff b).mp all).2.1
  · exact fixed stage .multiple (Nat.zero_le _) nofun nofun
      fun all => wrong ((checkBlockRule_check_iff b).mp all).2.2.1
  refine transactions now host cover.toSetCover sum fits.1 (left.imp fun k all =>
      room_fewer (n := 12) (by rwa [Nat.zero_add, Nat.add_assoc]))
    (fun wrong tx d u g heap few bad => ?_) fun each u g heap stage wish u3 spot => ?_
  · rw [Nat.zero_add] at few
    refine from_there (message now host cover.heaps cover.makers bad (left.imp fun k all =>
      room_fewer (n := txCost b.txs.val - d) ?_)) ?_
    · rwa [Nat.add_assoc, show d + 12 + (txCost b.txs.val - d) = txCost b.txs.val + 12 by omega]
    rintro w g fin ⟨saved, halt⟩
    exact reject saved halt (by omega)
      fun all => wrong ((checkBlockRule_check_iff b).mp all).2.2.2.1
  rw [Nat.zero_add] at stage
  refine counts now host stage wish u3 spot fits (fun u g heap stage spot wrong => ?_)
    fun u g heap stage wish u3 few => ?_
  · exact fixed stage .counts (by omega) (fun _ => spot) nofun
      fun all => wrong ((checkBlockRule_check_iff b).mp all).2.2.2.2
  have rule := (checkBlockRule_check_iff b).mpr ⟨fits, one, later, each, few⟩
  refine remembered host now stage wish u3 (fun u g u4 df u14 => ?_)
    fun work' root' u g fin saved keep store u4 df u14 => ?_
  · exact ended host site (before stage.saved) u4 df u14 (by decide) fun q q0 =>
      ⟨total stage.step (by omega), now.valid stage.step,
        .inl ⟨⟨work, root, rule⟩, q0, stage.fresh⟩⟩
  · have valid := now.valid stage.step
    have last : Since H [] [(r 7 + 104#64, 1)] 0 heap fin :=
      .changes store (by simpa using valid.1.taken)
    have flagState := site.flagState
    have copy := last.copy valid.2.taken (by simpa using by region)
    have same : readLE fin (r 7 + 106#64) 1 = readLE heap (r 7 + 106#64) 1 := by x_fact
    refine ended host site (before saved) u4 df u14 (by decide) fun q q0 =>
      ⟨(total stage.step (by omega)).trans last (by simp) (by simpa using .inl (.inl .refl)),
        ⟨⟨valid.1.own, last.owned valid.1.taken, fun _ => ⟨?_, ?_, rule⟩⟩, valid.2.own,
          last.owned valid.2.taken, same ▸ valid.2.value⟩,
        .inl ⟨⟨work, root, rule⟩, q0, stage.fresh.since last ?_⟩⟩
    · exact work.resolve_left work'
    · exact root.resolve_left root'
    · simpa using (flagState.mono_right (by region)).symm

end BtcLean.Impl.ISA.X86.Chain
