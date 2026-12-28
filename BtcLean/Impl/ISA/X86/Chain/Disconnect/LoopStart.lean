import BtcLean.Impl.ISA.X86.Chain.Disconnect.TxLoop

/-!
# `DisconnectBlock` before its loop

Checked claims:

* `leads_loopStart`: the function computes the addresses for the last transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Unused changes_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v block index vb b : Word} {r : Nat → Word} {F₀ F : List (Word × Nat)} {c cap n : Nat}
  {rows : List UndoRow} {coins : UtxoSet} {whole : Nat → Nat → Prop} {m₀ m₁ m : Memory}
  {post : State → Prop}

/-- The number of the last transaction, in 32 bits. -/
private theorem last_number (small : n < 2 ^ 30) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (n + 1)) - 1#32 = BitVec.ofNat 32 n ∧
      ¬(BitVec.ofNat 32 n).toInt < 0 ∧
      BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have low : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.setWidth_ofNat_of_le (by decide), BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · rw [BitVec.toInt_eq_toNat_cond, low, ite_eq_left (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, low, BitVec.toNat_ofNat]

/-- The offsets of the last transaction. -/
private theorem last_offsets (small : n < 2 ^ 30) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n ∧
      BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) ∧
      (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 3 + 18446744073709551592#64 =
        BitVec.ofNat 64 (24 * n) - 24#64 := by
  have low : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega)]
  rw [BitVec.ofNat_mul, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x at low
  have bound : x < 1073741824#64 := by
    rw [BitVec.lt_def, low]
    exact small
  clear low
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

set_option maxRecDepth 65536 in
/-- The function starts its loop with the last of `n + 1` transactions. -/
theorem leads_loopStart (code : Linked p CoreDisconnectAMD64.image m₀) (ground : Ground p H r F₀ m₀)
    (small : n < 2 ^ 30) (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (new : ∀ g ∈ undoDataRanges b cap rows, Unused H m₀ g)
    (walk : Walk V r v F₀ m₀ c F coins m) (locals : Locals r fs block index v m₀ m)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F whole m) {u : Nat → Word} {f : Flags}
    (u0 : u 0 = BitVec.ofNat 64 (n + 1)) (u1 : u 1 = vb) (u4 : u 4 = r 4 - 456#64)
    (u5 : u 5 = r 4 - 8#64) (u13 : (u 13).setWidth 8 = 1#8) (df : Forward u)
    (next : ∀ q g mid, Walk V r v F₀ m₀ c F coins mid → Locals r fs block index v m₀ mid →
      UndoNow p H (r 4 - 392#64) b cap rows F whole mid → q 1 = vb → q 4 = r 4 - 456#64 →
      q 5 = r 4 - 8#64 → (q 13).setWidth 8 = 1#8 → q 14 = 14757395258967641293#64 → Forward q →
      readLE mid (r 4 - 416#64) 8 = BitVec.ofNat 64 (16 * n) →
      readLE mid (r 4 - 448#64) 8 = BitVec.ofNat 64 (24 * n) - 24#64 →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 285#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 231#64, u, f, m, fs⟩ post := by
  have stack := ground.stack
  unfold disconnectStack at stack
  have code' := (code.frozen walk.same) .disconnectBlock
  have blockAt := locals.block
  x_run code' 285
  obtain ⟨last, positive, wide⟩ := last_number small
  rw [last, ite_eq_right positive, wide]
  x_run code' 285
  obtain ⟨narrow, sixteen, twentyfour⟩ := last_offsets small
  rw [narrow, sixteen, twentyfour]
  have changes : Changes [(r 4 - 416#64, 8), (r 4 - 448#64, 8)] m
      (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551200#64)
        (BitVec.ofNat 64 (16 * n))) (r 4 + 18446744073709551168#64)
        (BitVec.ofNat 64 (24 * n) - 24#64)) := by region
  obtain ⟨walk', undo', -⟩ := walk.writes ground changes (by
      unfold disconnectStack
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨by region, by region⟩) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨by region, by region⟩) undo was new
  have kept : ∀ (a : Word) (k : Nat), Apart (r 4 - 416#64, 8) (a, k) →
      Apart (r 4 - 448#64, 8) (a, k) → Copy m (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m
        (r 4 + 18446744073709551200#64) (BitVec.ofNat 64 (16 * n)))
        (r 4 + 18446744073709551168#64) (BitVec.ofNat 64 (24 * n) - 24#64)) a a k :=
    fun a k x y => changes_copy changes
      (List.forall_mem_cons.mpr ⟨x, List.forall_mem_singleton.mpr y⟩)
  have locals' := locals.kept (kept _ _ (by region) (by region))
    (kept _ _ (by region) (by region)) (kept _ _ (by region) (by region))
    (kept _ _ (by region) (by region))
  exact next _ _ _ walk' locals' undo' u1 u4 u5 u13 rfl df (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
