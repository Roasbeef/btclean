import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.NodeMade
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Regs
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Site
import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
  # The new node of the header table in Core on RV64

  Checked claims:
  * `index_node`: the function makes a node with the block hash and an index entry with
    the fields of the header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word} {x : BlockHeader}
  {rest : Branch} {r u : Nat → Word} {m heap : Memory}

/-- The low half of a word that holds two fields. -/
private theorem low_half (v w : BitVec 32) : (((v.setWidth 64 ||| w.setWidth 64 <<< 32) >>>
    0).setWidth 32).setWidth 64 = v.setWidth 64 := by
  ext i lt
  simp

/-- The high half. -/
private theorem high_half (v w : BitVec 32) : (((v.setWidth 64 ||| w.setWidth 64 <<< 32) >>>
    32).setWidth 32).setWidth 64 = w.setWidth 64 := by
  refine BitVec.eq_of_toNat_eq ?_
  have := v.isLt
  have := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_or,
    BitVec.toNat_shiftLeft, Nat.shiftRight_or_distrib]
  rw [Nat.mod_eq_of_lt (a := v.toNat) (by omega), Nat.mod_eq_of_lt (a := w.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (a := v.toNat) (by omega), Nat.zero_or]
  omega

/-- Copied bytes. -/
private theorem spells_copied {out : Memory} {dst src : Word} {xs : List UInt8} {n : Nat}
    (h : Spells src xs heap) (size : xs.length = n) (copy : Copy heap out dst src n) :
    Spells dst xs out := fun i lt => (copy i (lt_of_lt_of_eq lt size)).trans (h i lt)

/-- One range with a cover. -/
private theorem parts_one {a : Word × Nat} {S : List (Word × Nat)} (one : ∃ r ∈ S, Part a r) :
    ∀ q ∈ [a], ∃ r ∈ S, Part q r := List.forall_mem_singleton.mpr one

/-- Two ranges with a cover each. -/
private theorem parts_two {a b : Word × Nat} {S : List (Word × Nat)} (one : ∃ r ∈ S, Part a r)
    (two : ∃ r ∈ S, Part b r) : ∀ q ∈ [a, b], ∃ r ∈ S, Part q r :=
  List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩

set_option maxRecDepth 65536 in
/-- The function makes the node. The registers then hold the arguments of the insertion. -/
theorem index_node (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (frame : IndexFrame p lib cell r heap) (same : Frozen p m heap)
    (changes : Changes [(r 2 - 5088#64, 5088)] m heap) (regs : IndexRegs cell M r u)
    (u25 : u 25 = r 2 - 296#64) (u22 : u 22 = BitVec.ofNat 64 (bucketOf n x.hash))
    (u23 : u 23 = hashCode x.hash) (hash : Spells (r 2 - 296#64) x.hash.bytes heap) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 142#64, u, heap⟩
      (Reached coreRV64HeaderInsertBase fun v out => ∃ z, NodeMade p lib H cell z x r m out ∧
        IndexRegs cell M r v ∧ v 1 = coreRV64AddToBlockIndexBase + 334#64 ∧ v 10 = M + 480#64 ∧
        v 11 = BitVec.ofNat 64 (bucketOf n x.hash) ∧ v 12 = hashCode x.hash ∧ v 13 = z ∧
        v 14 = 1#64) := by
  obtain ⟨host, _, _, _, _, cover, link, stack, stackTaken, _, _, _, _, _, _, _, _, _, _, head, _,
    _, _, _, _, room⟩ := site
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u2, u9, u18, u19, u20, u24, kept⟩ := regs
  have code' := code .addToBlockIndex
  have head := head.frozen same
  have step : Since H [] _ 0 m heap := .changes changes (by simpa using stackTaken)
  rv_run code'
  rv_heap (leads_new (n := 200) cover.heaps (room := by
    rw [units_one (by decide)]
    obtain ⟨k, room⟩ := room
    exact step.left ⟨k + units (8 * (4 * ks.length + 32)) + 1, by
      rwa [Nat.zero_add, Nat.add_assoc]⟩)) with q out same1 kept1 grant
  obtain ⟨z, q10⟩ : ∃ z, q 10 = z := ⟨_, rfl⟩
  rw [q10] at grant
  have own := granted_own grant
  have taken := step.owned stackTaken
  have stackGap : Apart (r 2 - 5088#64, 5088) (z, 200) := ((unused_grant grant).apart taken).symm
  have mid : Since H [] [(r 2 - 5088#64, 5088)] 1 m out := (step.trans (.grant grant) (by simp)
    fun q mem => .inl ⟨_, .head _, by
      rw [List.mem_singleton.mp mem]
      region⟩).less (by rw [units_one (by decide)])
  have fresh : Unused H m (z, 200) := (unused_grant grant).since step
  have top (a : Word) (k : Nat) (part : Part (a, k) (r 2 - 320#64, 320)) :
      Copy heap out a a k := keeps_copy grant.keeps (taken_part taken (part.trans (by region)))
    (by simpa using Apart.mono_right (by region) part)
  have frame := frame.copied same1 (top _ _ (by region))
  have hash1 : Spells (r 2 - 296#64) x.hash.bytes out := fun i lt =>
    (top (r 2 - 296#64) 32 (by region) i (lt_of_lt_of_eq lt x.hash.length_val)).trans (hash i lt)
  rv_run code'
  refine leads_pause (known := fun e => Changes [(z, 8)] out e ∧ Host p lib cell e ∧
    Linked p CoreIndexRV64.image e ∧ HeaderAt p (r 11) x e ∧ Frozen p m e)
    ⟨by region, by assumption, by assumption, by assumption, by assumption⟩ ?_
  rintro e ⟨stores1, host, code, head, same⟩
  have hash2 : Spells (r 2 + 18446744073709551320#64) x.hash.bytes e := by
    rw [show r 2 + 18446744073709551320#64 = r 2 - 296#64 by bv_omega]
    exact spells_across hash1 stores1 x.hash.length_val (clear_cons (by region) clear_nil)
  rv_call (leads_copy (n := 32) (al := 8) (be := 8) host.bytes) with q1 out1 changes1 copied
  obtain ⟨_, copied⟩ := copied
  have hash3 : Spells (z + 8#64) x.hash.bytes out1 := fun i lt =>
    (copied i (lt_of_lt_of_eq lt x.hash.length_val)).trans (hash2 i lt)
  have code' := code .addToBlockIndex
  rv_run code'
  refine leads_pause (known := fun e => Changes [(z + 40#64, 40)] out1 e ∧ Host p lib cell e ∧
    Linked p CoreIndexRV64.image e ∧ HeaderAt p (r 11) x e ∧ Frozen p m e ∧
    readLE e (z + 48#64) 8 = 0#64 ∧ readLE e (z + 56#64) 8 = 0#64 ∧
    readLE e (z + 64#64) 4 = 0#64) ⟨by region, by assumption, by assumption, by assumption,
      by assumption, by rv_fact, by rv_fact, (by rv_fact; rfl)⟩ ?_
  rintro e2 ⟨stores3, host, code, head, same, none, none', zero⟩
  rv_call (leads_clear (n := 32) (be := 8) host.bytes) with q2 out2 changes2 clear
  obtain ⟨_, clear⟩ := clear
  have code' := code .addToBlockIndex
  have shown := head.object.shown
  have ⟨_, version, previous, root, time, bits, nonce⟩ := head
  rv_run code'
  refine leads_pause (known := fun e => Changes [(z + 112#64, 76)] out2 e ∧
    EntryFields z x e ∧ readLE e (z + 48#64) 8 = 0#64 ∧ readLE e (z + 56#64) 8 = 0#64 ∧
    readLE e (z + 64#64) 4 = 0#64 ∧ readLE e (z + 128#64) 4 = 0#64 ∧ Frozen p m e)
    ⟨by region, ?_, by rv_fact, by rv_fact, by rv_fact, (by rv_fact; rfl), by assumption⟩ ?_
  · refine ⟨?_, ?_, ?_, spells_copied root x.merkleRoot.length_val ?_, ?_, ?_, ?_⟩
    · rv_fact
      rfl
    · rv_fact
    · rv_fact
      exact low_extended _
    · refine copy_four (n := 28) (copy_four (n := 24) (copy_four (n := 20) (copy_four (n := 16)
        (copy_four (n := 12) (copy_four (n := 8) (copy_four (n := 4) (copy_four (n := 0) copy_zero
        ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      all_goals
        rv_fact
        exact low_signed _ _
    · rv_fact
      exact low_half _ _
    · rv_fact
      exact high_half _ _
    · rv_fact
      exact low_extended _
  rintro fin ⟨stores2, fields, previous, skip, height, status, same⟩
  have total : Changes [(z, 200), (r 2 - 5088#64, 4768)] out fin := by
    refine ((((stores1.parts ?_).trans (changes1.parts ?_)).trans (stores3.parts ?_)).trans
      (changes2.parts ?_)).trans (stores2.parts ?_)
    · exact parts_one ⟨_, .head _, by region⟩
    · exact parts_two ⟨_, .head _, by region⟩ ⟨_, .tail _ (.head _), by region⟩
    · exact parts_one ⟨_, .head _, by region⟩
    · exact parts_two ⟨_, .head _, by region⟩ ⟨_, .tail _ (.head _), by region⟩
    · exact parts_one ⟨_, .head _, by region⟩
  have mine : H.Owned out z 200 := H.inside out z 200 grant.live
  have both : ∀ q ∈ [(z, 200), (r 2 - 5088#64, 4768)], H.Owned out q.1 q.2 := by
    refine List.forall_mem_cons.mpr ⟨mine, List.forall_mem_singleton.mpr ?_⟩
    exact taken_part (mid.owned stackTaken) (by dsimp only; region)
  have last := Since.changes total both
  have frozen : Frozen p out fin := changes_frozen (rs := [(z, 200), (r 2 - 5088#64, 5088)])
    (total.parts (parts_two ⟨_, .head _, .refl⟩ ⟨_, .tail _ (.head _), by region⟩))
      (List.forall_mem_cons.mpr ⟨own.write, List.forall_mem_singleton.mpr stack.write⟩)
  have hash4 : Spells (z + 8#64) x.hash.bytes fin := by
    refine spells_across (spells_across (spells_across hash3 stores3 x.hash.length_val ?_) changes2
      x.hash.length_val ?_) stores2 x.hash.length_val ?_
    · exact clear_cons (by region) clear_nil
    · exact clear_cons (by region) (clear_cons (by region) clear_nil)
    · exact clear_cons (by region) clear_nil
  refine .done ⟨rfl, ?_⟩
  dsimp only
  refine ⟨z, ⟨frame.copied frozen (changes_copy total (List.forall_mem_cons.mpr ⟨by region,
      List.forall_mem_singleton.mpr (by region)⟩)), same, (mid.trans last (by simp) ?_).less
        (by simp), own, last.blocks _ _ (by decide) grant.nonzero grant.live (by simp), fresh,
          hash4, fields, previous, skip, height, status⟩,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩,
    (by rv_fact; rfl), by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  exact List.forall_mem_cons.mpr ⟨.inr fresh, List.forall_mem_singleton.mpr
    (.inl ⟨_, .head _, by region⟩)⟩

end BtcLean.Impl.ISA.RV64.Chain
