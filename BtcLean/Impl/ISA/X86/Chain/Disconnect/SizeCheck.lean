import BtcLean.Impl.ISA.X86.Chain.Disconnect.LoopStart

/-!
# The checks of `DisconnectBlock` before its loop

The undo data must have a row for each transaction except the coinbase. Two old blocks repeat the
coinbase of an earlier block. At their heights the function compares the hash of the block with a
constant, and stores the result in a byte that matters only for an output that does not agree with
its coin.

Checked claims:

* `leads_sizeCheck`: the function goes on to its loop.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given Unused changes_copy fixed_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v block index vb hp b : Word} {r : Nat → Word} {F₀ F : List (Word × Nat)}
  {c cap n height : Nat} {rows : List UndoRow} {coins : UtxoSet} {whole : Nat → Nat → Prop}
  {m₀ m₁ m : Memory} {post : State → Prop}

/-- The numbers of rows and transactions that the function computes. -/
private theorem both_counts {n : Nat} (small : n < 2 ^ 30) :
    (b + BitVec.ofNat 64 (24 * n) - b).sshiftRight 3 * 12297829382473034411#64 + 1#64 =
        BitVec.ofNat 64 (n + 1) ∧
      (vb + BitVec.ofNat 64 (16 * (n + 1)) - vb).sshiftRight 4 = BitVec.ofNat 64 (n + 1) := by
  have shift (w k : Nat) (low : w * 2 ^ k < 2 ^ 63) :
      (BitVec.ofNat 64 (w * 2 ^ k)).sshiftRight k = BitVec.ofNat 64 w := by
    have value : (BitVec.ofNat 64 (w * 2 ^ k)).toNat = w * 2 ^ k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := w * 2 ^ k) (by omega)]
    have positive : (BitVec.ofNat 64 (w * 2 ^ k)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, value]
      omega
    have le : w ≤ w * 2 ^ k := Nat.le_mul_of_pos_right w (Nat.two_pow_pos k)
    rw [BitVec.sshiftRight_eq_of_msb_false positive]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := w) (by omega),
      Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel w (Nat.two_pow_pos k)]
  have one : BitVec.ofNat 64 3 * 12297829382473034411#64 = 1#64 := by decide
  constructor
  · rw [BitVec.add_comm b, BitVec.add_sub_cancel, show 24 * n = 3 * n * 2 ^ 3 by omega,
      shift (3 * n) 3 (by omega), BitVec.ofNat_mul, BitVec.mul_comm (BitVec.ofNat 64 3),
      BitVec.mul_assoc, one, BitVec.mul_one, BitVec.ofNat_add]
  · rw [BitVec.add_comm vb, BitVec.add_sub_cancel, show 16 * (n + 1) = (n + 1) * 2 ^ 4 by omega,
      shift (n + 1) 4 (by omega)]

/-- The ranges that the checks write. -/
private def checkCells (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 400#64, 8), (r 4 - 417#64, 1), (r 4 - 360#64, 128)]

/-- The parts of the frame that the checks leave alone. -/
private theorem cells_apart (r : Nat → Word) :
    (∀ q ∈ checkCells r, Part q (r 4 - 66072#64, 66072) ∧ Apart q (r 4 - 392#64, 24)) ∧
      ∀ q ∈ checkCells r, Apart q (r 4 - 456#64, 8) ∧ Apart q (r 4 - 440#64, 16) ∧
        Apart q (r 4 - 408#64, 8) ∧ Apart q (r 4 - 64#64, 72) := by
  unfold checkCells
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨⟨by region, by region⟩, ⟨by region, by region⟩, by region, by region⟩,
    ⟨by region, by region, by region, by region⟩, ⟨by region, by region, by region, by region⟩,
    by region, by region, by region, by region⟩

set_option maxRecDepth 65536 in
/-- The function compares the numbers of rows and transactions, and the height with the two
exceptions. -/
theorem leads_sizeCheck (host : Host p lib fs) (code : Linked p CoreDisconnectAMD64.image m₀)
    (ground : Ground p H r F₀ m₀) (small : rows.length < 2 ^ 30)
    (constants : Given (user p) 16 (coreAMD64DisconnectExceptionsBase, 64))
    (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (new : ∀ g ∈ undoDataRanges b cap rows, Unused H m₀ g)
    (vtx : Given (user p) 8 (block + 80#64, 16)) (vtxAt : readLE m₀ (block + 80#64) 8 = vb)
    (vtxEnd : readLE m₀ (block + 88#64) 8 = vb + BitVec.ofNat 64 (16 * (rows.length + 1)))
    (indexGiven : Given (user p) 4 (index + 24#64, 4))
    (heightAt : readLE m₀ (index + 24#64) 4 = BitVec.ofNat 64 height)
    (hashed : Given (user p) 8 (index, 8)) (hashedAt : readLE m₀ index 8 = hp)
    (text : Given (user p) 1 (hp, 32))
    (walk : Walk V r v F₀ m₀ c F coins m) (locals : Locals r fs block index v m₀ m)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F whole m) {u : Nat → Word} {f : Flags}
    (u0 : (u 0).setWidth 8 = 1#8) (u4 : u 4 = r 4 - 456#64) (u5 : u 5 = r 4 - 8#64)
    (df : Forward u)
    (next : ∀ q g mid, Walk V r v F₀ m₀ c F coins mid → Locals r fs block index v m₀ mid →
      UndoNow p H (r 4 - 392#64) b cap rows F whole mid → q 1 = vb → q 4 = r 4 - 456#64 →
      q 5 = r 4 - 8#64 → (q 13).setWidth 8 = 1#8 → q 14 = 14757395258967641293#64 → Forward q →
      readLE mid (r 4 - 416#64) 8 = BitVec.ofNat 64 (16 * rows.length) →
      readLE mid (r 4 - 448#64) 8 = BitVec.ofNat 64 (24 * rows.length) - 24#64 →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 285#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 105#64, u, f, m, fs⟩ post := by
  have stack := ground.stack
  unfold disconnectStack at stack
  have code' := (code.frozen walk.same) .disconnectBlock
  have blockAt := locals.block
  have indexAt := locals.index
  obtain ⟨head, last, -⟩ := undo.head
  rw [show r 4 - 392#64 + 8#64 = r 4 - 384#64 by bv_omega] at last
  have read (a : Word) (k : Nat) (given : Fixed (writes p) (a, k)) (le : k ≤ 8) :
      readLE m a k = readLE m₀ a k := read_copied (fixed_copy (p := user p) walk.same given)
  have fixed : Fixed (writes p) (block + 80#64, 16) := vtx.fixed
  have vtxShown : Shown (reads p) 8 (block + 80#64, 16) := vtx.shown
  have firstNow := (read (block + 80#64) 8 (by region) (by decide)).trans vtxAt
  have endNow := (read (block + 88#64) 8 (by region) (by decide)).trans vtxEnd
  have heightNow := (read _ 4 indexGiven.fixed (by decide)).trans heightAt
  have heightShown : Shown (reads p) 4 (index + 24#64, 4) := indexGiven.shown
  have hashedNow := (read _ 8 hashed.fixed (by decide)).trans hashedAt
  have hashedShown : Shown (reads p) 8 (index, 8) := hashed.shown
  have textShown : Shown (reads p) 1 (hp, 32) := text.shown
  have away (a : Word) (k : Nat) (given : Fixed (writes p) (a, k)) :
      Apart (r 4 - 66072#64, 66072) (a, k) := fun x hit other => by
    obtain ⟨i, lt, eq⟩ := hit.offset
    exact given x other (eq ▸ stack.write.2 i lt)
  have heightOff := away _ _ indexGiven.fixed
  have hashedOff := away _ _ hashed.fixed
  have textOff := away _ _ text.fixed
  have tableOff : Apart (r 4 - 66072#64, 66072) (12679936#64, 64) := away _ _ constants.fixed
  have table : Shown (reads p) 16 (12679936#64, 64) := constants.shown
  obtain ⟨⟨x0, k0⟩, ⟨x1, k1⟩, ⟨x2, k2⟩, ⟨x3, k3⟩⟩ : (∃ x, readLE m 12679936#64 8 = x) ∧
    (∃ x, readLE m 12679944#64 8 = x) ∧ (∃ x, readLE m 12679952#64 8 = x) ∧
    ∃ x, readLE m 12679960#64 8 = x := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
  obtain ⟨⟨y0, l0⟩, ⟨y1, l1⟩, ⟨y2, l2⟩, ⟨y3, l3⟩⟩ : (∃ x, readLE m 12679968#64 8 = x) ∧
    (∃ x, readLE m 12679976#64 8 = x) ∧ (∃ x, readLE m 12679984#64 8 = x) ∧
    ∃ x, readLE m 12679992#64 8 = x := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
  obtain ⟨⟨z0, w0⟩, ⟨z1, w1⟩, ⟨z2, w2⟩, ⟨z3, w3⟩⟩ : (∃ x, readLE m hp 8 = x) ∧
    (∃ x, readLE m (hp + 8#64) 8 = x) ∧ (∃ x, readLE m (hp + 16#64) 8 = x) ∧
    ∃ x, readLE m (hp + 24#64) 8 = x := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
  have real : hp ≠ 0#64 := host.live (by region)
  x_run code'
  rw [u0, ite_eq_right (by decide : ¬(1#8 : BitVec 8) = 0#8)]
  x_run code'
  obtain ⟨rowsIs, txsIs⟩ := both_counts (b := b) (vb := vb) small
  rw [rowsIs, txsIs, ite_eq_left rfl]
  obtain ⟨cells, clear_⟩ := cells_apart r
  have enter : ∀ (w : Nat → Word) (g : Flags) (mid : Memory), Changes (checkCells r) m mid →
      w 0 = BitVec.ofNat 64 (rows.length + 1) → w 1 = vb → w 4 = r 4 - 456#64 →
      w 5 = r 4 - 8#64 → (w 13).setWidth 8 = 1#8 → Forward w →
      Leads p lib ⟨4158439#64, w, g, mid, fs⟩ post := by
    intro w g mid changes w0 w1 w4 w5 w13 wdf
    obtain ⟨walk', undo', -⟩ := walk.writes ground changes (fun q mem => (cells q mem).1)
      (fun q mem => (cells q mem).2) undo was new
    have locals' := locals.kept (changes_copy changes fun q mem => (clear_ q mem).1)
      (changes_copy changes fun q mem => (clear_ q mem).2.1)
      (changes_copy changes fun q mem => (clear_ q mem).2.2.1)
      (changes_copy changes fun q mem => (clear_ q mem).2.2.2)
    exact leads_loopStart code ground small was new walk' locals' undo' w0 w1 w4 w5 w13 wdf next
  have clean : (BitVec.setWidth 64 (BitVec.setWidth 32 (u 0))).setWidth 8 = 1#8 := by
    rw [← u0]
    ext i lt
    simp
  x_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · x_run code'
    rw [ite_eq_right real]
    x_run code'
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · x_run code'
      refine leads_branch (fun _ => ?_) fun _ => ?_
      · x_run code' 231
        exact enter _ _ _ (by unfold checkCells; region) rfl rfl u4 u5 clean df
      · x_run code' 231
        exact enter _ _ _ (by unfold checkCells; region) rfl rfl u4 u5 clean df
    · x_run code' 231
      exact enter _ _ _ (by unfold checkCells; region) rfl rfl u4 u5 clean df
  · x_run code'
    refine leads_branch (fun yes => ?_) fun no => ?_
    · x_run code'
      rw [ite_eq_right real]
      x_run code'
      refine leads_branch (fun _ => ?_) fun _ => ?_
      · x_run code'
        refine leads_branch (fun _ => ?_) fun _ => ?_
        · x_run code' 231
          exact enter _ _ _ (by unfold checkCells; region) rfl rfl u4 u5 clean df
        · x_run code' 231
          exact enter _ _ _ (by unfold checkCells; region) rfl rfl u4 u5 clean df
      · x_run code' 231
        exact enter _ _ _ (by unfold checkCells; region) rfl rfl u4 u5 clean df
    · exact enter _ _ _ (by unfold checkCells; region) rfl rfl u4 u5 clean df

end BtcLean.Impl.ISA.X86.Chain
