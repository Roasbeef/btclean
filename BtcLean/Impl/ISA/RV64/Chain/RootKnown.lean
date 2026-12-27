import BtcLean.Impl.ISA.RV64.Chain.Texts
import BtcLean.Impl.ISA.RV64.Chain.RootFrame

/-!
  # CheckMerkleRoot in Core on RV64

  Checked claims:
  * `leads_checkMerkleRoot`: the function returns true exactly if the block
    satisfies `Block.MerkleChecked`. It then sets the flag of the block.
    Otherwise it records the rejection `BLOCK_MUTATED` in the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {b : BtcLean.Block}
  {m mid heap : Memory} {r u : Nat → Word} {cell : Word}

/-- The registers after the prologue. -/
structure RootCheckRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The block. -/
  u8 : u 8 = r 10
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The result false. -/
  u19 : u 19 = 0#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

/-- The function knows the root and the flag. -/
structure RootKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (b : BtcLean.Block) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootCheckSaved p lib cell r heap
  /-- The registers. -/
  regs : RootCheckRegs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The changes so far. -/
  step : Since H [] [(r 2 - 4624#64, 4624)] (rootCost b.txs.val.length) m heap
  /-- The comparison with the header. -/
  root : u 10 = 0#64 ↔ (computeMerkleRoot (b.txs.val.map Tx.txid)).1 = b.header.merkleRoot
  /-- The flag for equal pairs. -/
  mutated : readLE heap (r 2 - 153#64) 1 =
    if (computeMerkleRoot (b.txs.val.map Tx.txid)).2 then 1#64 else 0#64

set_option maxRecDepth 65536 in
/-- The computation of the root and the comparison. -/
theorem rootKnown (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : CheckCover p lib H) (site : RootCheckSite p H b r m)
    (room : ∃ k, H.room m (k + rootCost b.txs.val.length))
    (unset : readLE m (r 10 + 106#64) 1 = 0#64) :
    Leads p lib ⟨coreRV64CheckMerkleRootBase, r, m⟩
      (Reached (coreRV64CheckMerkleRootBase + 114#64) (RootKnown p lib H cell b r m)) := by
  obtain ⟨link, stack, stackTaken, header, txs, flag, flagGap, _, _, _, small⟩ := site
  have flagOwn := flag.own
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .checkMerkleRoot
  have later : Later p m m := .refl
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun mid => RootCheckSaved p lib cell r mid ∧
    Changes [(r 2 - 4624#64, 4624)] m mid ∧ HeaderAt p (r 10) b.header mid ∧
    TxsAt p (r 10 + 80#64) b.txs.val mid ∧ Later p m mid)
    ⟨?_, by region, by assumption, by assumption, by assumption⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨saved, old, header, txs, later⟩
  have before : Since H [] [(r 2 - 4624#64, 4624)] 0 m mid :=
    .changes old (by simpa using stackTaken)
  have taken := before.owned stackTaken
  have code := saved.code
  have host := saved.host
  have site (w : Nat → Word) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 160#64)
      (w10 : w 10 = r 2 - 152#64) (w11 : w 11 = r 10) (w12 : w 12 = r 2 - 153#64) :
      BlockSite p H 4464 b.txs.val w mid := by
    have low : r 2 - 160#64 - BitVec.ofNat 64 4464 = r 2 - 4624#64 := by
      rw [BitVec.sub_sub]
      rfl
    refine ⟨w1, ?_, ?_, by rwa [w11], small, ?_⟩
    · rw [w2, low]
      region
    · rw [w2, low, w10, w12]
      refine ⟨taken.head 4464 (by decide), by region, taken_part taken (by region), by region,
        .inr ⟨by region, taken_part taken (by region), by region, by region⟩⟩
    · obtain ⟨k, all⟩ := room
      refine ⟨k, before.room _ ?_⟩
      rwa [rootCost, Nat.add_comm (units _), ← Nat.add_assoc, Nat.add_right_comm] at all
  refine leads_forget (known := fun w => w 1 = 2909592#64 ∧ w 10 = r 2 - 152#64 ∧ w 11 = r 10 ∧
    w 12 = r 2 - 153#64 ∧ w 18 = r 2 - 152#64 ∧ RootCheckRegs cell r w) ⟨by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, ?_⟩ ?_
  · constructor <;> rv_fact
  rintro w ⟨w1, w10, w11, w12, w18, u2, u8, u9, u19, u20, kept⟩
  rv_heap (leads_blockMerkleRoot (cell := cell) host code cover.toRootCover
    (site _ ?_ ?_ ?_ ?_ ?_)) with q out same keeps ⟨q10, done⟩
  rw [show w 2 - 4464#64 = r 2 - 4624#64 by rw [u2, BitVec.sub_sub]; rfl, w10, w12] at done
  have asked := host.live (show Shown p.readable 1 (r 2 - 153#64, 1) by region)
  have root := done.root
  have mutated := done.flag asked
  have next := done.since
  have saved := saved.copied (by assumption) (by assumption)
    (next.copy (taken_part taken (by region)) (by simpa using ⟨by region, by region, by region⟩))
    (fixed_copy same guardFixed)
  have step : Since H [] [(r 2 - 4624#64, 4624)] (rootCost b.txs.val.length) m out :=
    (before.trans next (by simp) (by simpa using ⟨.inl (by region), .inl (by region),
      .inl (by region)⟩)).less (by omega)
  have code := saved.code
  have host := saved.host
  have code' := code .checkMerkleRoot
  have header : HeaderAt p (r 10) b.header out := by assumption
  have ⟨object, _, _, wanted, _, _, _⟩ := header
  have left : Shown p.readable 1 (r 10 + 36#64, 32) :=
    shown_slice object.shown (o := 36) (by decide)
  have fixed : Fixed p.writable (r 10 + 36#64, 32) :=
    object.fixed.part (part_slice (o := 36) (by decide))
  rv_run code'
  rv_call (leads_equalBytes (n := 32) (al := 1) (be := 1) cover.compare) with q fin changes
    ⟨zero, _⟩
  rw [show w 2 - 4096#64 = r 2 - 4256#64 by rw [u2, BitVec.sub_sub]; rfl] at changes
  have last : Since H [] [(r 2 - 4256#64, 4096)] 0 out fin :=
    .changes changes (by
      simpa using taken_part (step.owned stackTaken) (by region))
  have saved := saved.copied (by assumption) (by assumption)
    (changes_copy changes (by simpa using by region))
    (changes_copy changes (by simpa using by region))
  refine .done ⟨rfl, saved, ?_, by assumption, (step.trans last (by simp)
    (by simpa using .inl (by region))).less (by omega), ?_, by rv_fact⟩
  · constructor
    case kept =>
      dsimp only
      rv_keeps
    all_goals rv_fact
  · rw [show r 2 + 18446744073709551464#64 = r 2 - 152#64 by bv_omega] at zero
    rw [zero, rootEqual_iff wanted root]
    exact eq_comm

end BtcLean.Impl.ISA.RV64.Chain
