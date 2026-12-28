import BtcLean.Impl.ISA.RV64.Chain.Go.ArrayRest
import BtcLean.Impl.ISA.X86.Chain.BtcdListStep
import BtcLean.Impl.ISA.X86.Chain.Go.Onward

/-!
  # The loop of btcd's Block.Transactions on x86-64

  The method makes a btcutil.Tx for each transaction of a block and stores its pointer in
  an array.

  Checked claims:
  * `leads_listLoop`: the loop makes the structures for the rest of the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Extends NewBoxes RawAt Off extends_keep keep_within
  owned_rest rest_apart)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S₀ : Given} {b : BtcLean.Block} {u : Nat → Word} {start : Memory}
  {a d entry fs : Word} {f : Flags}

/-- What the method returns. -/
structure ListResult (G : Program) (S : Given) (m : Memory) (a d e : Word) (n : Nat)
    (rest : List Tx) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The slice. -/
  ptr : q 0 = d
  /-- Its length. -/
  len : q 3 = BitVec.ofNat 64 n
  /-- Its capacity. -/
  cap : q 1 = BitVec.ofNat 64 n
  /-- The block has the slice. -/
  ptr' : readLE heap (a + 72#64) 8 = d
  /-- It has the length. -/
  len' : readLE heap (a + 80#64) 8 = BitVec.ofNat 64 n
  /-- It has the capacity. -/
  cap' : readLE heap (a + 88#64) 8 = BitVec.ofNat 64 n
  /-- The flag is set. -/
  flag : readLE heap (a + 96#64) 1 = 1#64
  /-- The structures. -/
  boxes : ∃ bs, NewBoxes G.base S m heap e bs rest

set_option maxRecDepth 65536 in
/-- The loop makes the structures for the rest of the transactions. -/
theorem leads_listLoop (rt : Runtime G) (types : MerkleTypes S₀)
    (room : ListRoom G u start a) (few : b.txs.val.length ≤ 2 ^ 20)
    (shown : Shown (reads G.p) 8 (a, 104)) (own₀ : Within S₀.I (a, 32))
    (msg : BlockAt G S₀ (S₀.data a) b)
    (raw : readLE S₀.start (a + 16#64) 8 = 0#64 ∨
      ∃ cap, RawAt G.base S₀ (a + 8#64) (Codec.encode b) cap) :
    ∀ (rest front : List Tx) (_ : b.txs.val = front ++ rest) (S : Given) (_ : Extends S₀ S)
      (r : Nat → Word) (g : Flags) (m : Memory) (e : Word) (_ : ListCode G m)
      (_ : Now G.base S ⟨u 4, listCells u a e rest.length, rest.length * G.fee, m⟩
        (u 4 + 18446744073709551528#64) (G.deep + 24) (listCells u a e rest.length)
        (listCells u a e rest.length ++ [(u 4, 8)]) [] (rest.length * G.fee) m)
      (_ : Midway G 80 u start r m) (_ : ListSlots u a d b.txs.val.length m)
      (_ : ListRegisters a d b.txs.val.length front.length r)
      (_ : Owned (reads G.p) (writes G.p) 8 (e, 8 * rest.length))
      (_ : Away (e, 8 * rest.length) [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8),
        (a + 72#64, 32), (u 4, 8)])
      (_ : Off G.base (e, 8 * rest.length))
      (_ : readLE S₀.start (a + 16#64) 8 ≠ 0#64 →
        r 2 = BitVec.ofNat 64 (txPlace b.txs.val.length front))
      (_ : d + BitVec.ofNat 64 front.length <<< 3 = e)
      (_ : ∀ j < rest.length, readLE m (e + BitVec.ofNat 64 (8 * j)) 8 = 0#64),
      Leads G.p G.lib ⟨0x77c04a#64, r, g, m, fs⟩
        (Returned G ⟨entry, u, f, m, fs⟩ (listCells u a e rest.length) (rest.length * G.fee)
          (ListResult G S₀ m a d e b.txs.val.length rest)) := by
  have flag := rt.flag
  have total := msg.count.small
  intro rest
  induction rest with
  | nil =>
    intro front shape S more r g m e code now mid slots regs array far off place slot zeros
    have length : b.txs.val.length = front.length := by rw [shape, List.append_nil]
    simp only [listCells, List.cons_append, List.nil_append] at now ⊢
    have ⟨at0, at1, at6, at7⟩ := regs
    list_open room mid slots code
    rw [← length] at at1
    xgo_run
    rw [ite_eq_left (le_refl _)]
    xgo_run
    xgo_return
    exact ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact,
      by simp only [readMemory]; decide, [], .nil⟩
  | cons tx rest ih =>
    intro front shape S more r g m e code now mid slots regs array far off place slot zeros
    rw [List.length_cons] at now array far off zeros ⊢
    rw [Nat.add_mul, Nat.one_mul] at now ⊢
    have old := mid.back
    refine leads_listStep (j := rest.length) rt types more room few shown own₀ msg raw shape rfl
      now code mid slots regs array far place zeros slot ?_
    intro q g heap c box clear one here mid regs at2 slots code now zeros
    have still := now.world.still
    have length : b.txs.val.length = front.length + (rest.length + 1) := by
      rw [shape, List.length_append, List.length_cons]
    have fa := room.frame_away
    have sa := room.spill_away
    simp only [listCells, List.cons_append, List.nil_append] at now clear ⊢
    have skirts := now.skirts
    have away : ∀ s ∈ [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8), (a + 72#64, 32),
        (e + 8#64, 8 * rest.length)], Away s [(c, 64), (e, 8)] := by
      simp only [List.forall_mem_cons]
      exact ⟨by region, by region, by region,
        List.forall_mem_cons.mpr ⟨by region,
          List.forall_mem_singleton.mpr (rest_apart (by omega))⟩, List.forall_mem_nil _⟩
    have onward := now.keep (K := [(c, 64), (e, 8)])
      (w' := listCells u a (e + 8#64) rest.length)
      (l' := [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8), (a + 72#64, 32),
        (e + 8#64, 8 * rest.length), (u 4, 8)])
      (List.forall_mem_cons.mpr ⟨(now.made _ List.mem_cons_self).lasting now.first
          (List.forall_mem_nil _), List.forall_mem_singleton.mpr
          ((off.part (by region)).lasting ((now.held (e, 8 * (rest.length + 1)) (by simp)).part
            (by region)))⟩) (by region) (by region) away
    have later := more.trans (extends_keep (rs := [(c, 64), (e, 8)]) still)
    have := ih (front ++ [tx]) (by rw [shape, List.append_assoc]; rfl) _ later q g heap (e + 8#64)
      code onward mid slots (by rwa [List.length_append, List.length_singleton]) (owned_rest array)
      (by region) (off.part (by region)) at2 (by
        rw [← slot, List.length_append, List.length_singleton, item_shift, item_shift,
          BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add])
      (fun i lt => by
        have := zeros i lt
        rwa [Nat.mul_add, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this)
    refine this.mono fun t back => ?_
    refine leave_onward now (by region) (mid.back.trans old.symm) back fun out => ?_
    obtain ⟨ptr, len, cap, ptr', len', cap', flag, bs, boxes⟩ := out
    have same := back.still onward.world room.high onward.able
    refine ⟨ptr, len, cap, ptr', len', cap', flag, c :: bs, ?_⟩
    exact boxes.cons one (now.made _ List.mem_cons_self) box now.live back.live
      ((read_still same (keep_within (List.mem_cons_of_mem _ List.mem_cons_self)) .refl).trans
        here)
      fun x hit => same x (keep_within List.mem_cons_self x hit)

end BtcLean.Impl.ISA.X86.Chain
