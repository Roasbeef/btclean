import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.RV64.Chain.BtcdHashToBig
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.BigAt
import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.RV64.Chain.PowVerdict

/-!
  # The proof-of-work check of btcd on RV64

  checkProofOfWork decodes the target of a header and compares it with zero
  and with the limit of the network. Then it hashes the header and compares
  the hash with the target. A flag turns off the second part.

  The proof has one part for each error message.

  Checked claims:
  * `leads_checkPow`: the function returns the verdict `powVerdict`. By
    `powVerdict_eq_none_iff` it returns no error exactly for the headers that
    meet the proof-of-work rule.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {a b a' b' d : Word} {len cap u v u' v' : Nat} {limit x y : Int}

set_option maxRecDepth 65536 in
/-- The error for a target that is not positive. -/
private theorem leads_lowTarget (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdHeaderRV64.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 24)], 8 * G.fee, m⟩ (r 2 + 18446744073709551400#64)
      (G.deep + 128) [(r 2 + 18446744073709551400#64, 216), (r 2 + 8#64, 24)]
      [(b, 8 * v), (a, 32), (r 2 + 18446744073709551400#64, 216), (r 2 + 8#64, 24)] []
      (2 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551400#64, 216))
    (obj : Shown G.p.readable 8 (a, 32)) (words : Shown G.p.readable 8 (b, 8 * v))
    (one : Apart (a, 32) (r 2 + 18446744073709551400#64, 216))
    (two : Apart (b, 8 * v) (r 2 + 18446744073709551400#64, 216))
    (value : Big heap a b u v x) (few : v ≤ 64)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551400#64) 8 = r 1)
    (top : q 2 = r 2 + 18446744073709551400#64) (thread : q 27 = G.thread)
    (thread' : r 27 = G.thread) (at_ : q 10 = a) :
    Leads G.p G.lib ⟨0x2f9dae#64, q, heap⟩
      (Returned G ⟨btcdRV64CheckPowBase, r, m⟩ [(r 2 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (some 8)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.sprintf _ _ _ [(a, 32), (b, 8 * v)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .big b u v x obj words (value.same (by region) (by region)) few (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a target above the limit. -/
private theorem leads_highTarget (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdHeaderRV64.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 24)], 8 * G.fee, m⟩ (r 2 + 18446744073709551400#64)
      (G.deep + 128) [(r 2 + 18446744073709551400#64, 216), (r 2 + 8#64, 24)]
      [(b, 8 * v), (a, 32), (r 2 + 18446744073709551400#64, 216), (r 2 + 8#64, 24)] []
      (2 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551400#64, 216))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (obj : Shown G.p.readable 8 (a, 32)) (words : Shown G.p.readable 8 (b, 8 * v))
    (one : Apart (a, 32) (r 2 + 18446744073709551400#64, 216))
    (two : Apart (b, 8 * v) (r 2 + 18446744073709551400#64, 216))
    (value : Big heap a b u v x) (few : v ≤ 64) (max : BigAt G S (r 11) d len cap limit)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551400#64) 8 = r 1)
    (slot : readLE heap (r 2 + 18446744073709551520#64) 8 = a)
    (slot' : readLE heap (r 2 + 16#64) 8 = r 11)
    (top : q 2 = r 2 + 18446744073709551400#64) (thread : q 27 = G.thread)
    (thread' : r 27 = G.thread) :
    Leads G.p G.lib ⟨0x2f9d5a#64, q, heap⟩
      (Returned G ⟨btcdRV64CheckPowBase, r, m⟩ [(r 2 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (some 8)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have shown' := max.shown
  have own' := max.own
  have words' := max.words
  have inner := max.inner
  replace now := (now.input own').input inner
  have still := now.world.still
  have skirts := now.skirts
  have now' : Big heap (r 11) d len cap limit := max.value.same
    (same_still (fun _ _ => rfl) still own') (same_still (fun _ _ => rfl) still inner)
  go_run
  go_call rt.sprintf _ _ _ [(a, 32), (b, 8 * v), (r 11, 32), (d, 8 * cap)] 2 with q heap
    ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .big b u v x obj words (value.same (by region) (by region)) few (by region)
    · exact .big d len cap limit shown' words' (now'.same (by region) (by region)) max.few
        (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a hash above the target. -/
private theorem leads_highHash (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdHeaderRV64.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 24)], 8 * G.fee, m⟩ (r 2 + 18446744073709551400#64)
      (G.deep + 128) [(r 2 + 18446744073709551400#64, 216), (r 2 + 8#64, 24)]
      [(b', 8 * v'), (a', 32), (b, 8 * v), (a, 32), (r 2 + 18446744073709551400#64, 216),
        (r 2 + 8#64, 24)] [] (2 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551400#64, 216))
    (obj : Shown G.p.readable 8 (a, 32)) (words : Shown G.p.readable 8 (b, 8 * v))
    (one : Apart (a, 32) (r 2 + 18446744073709551400#64, 216))
    (two : Apart (b, 8 * v) (r 2 + 18446744073709551400#64, 216))
    (value : Big heap a b u v x) (few : v ≤ 64)
    (obj' : Shown G.p.readable 8 (a', 32)) (words' : Shown G.p.readable 8 (b', 8 * v'))
    (one' : Apart (a', 32) (r 2 + 18446744073709551400#64, 216))
    (two' : Apart (b', 8 * v') (r 2 + 18446744073709551400#64, 216))
    (value' : Big heap a' b' u' v' y) (few' : v' ≤ 64)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551400#64) 8 = r 1)
    (slot : readLE heap (r 2 + 18446744073709551520#64) 8 = a)
    (slot' : readLE heap (r 2 + 18446744073709551512#64) 8 = a')
    (top : q 2 = r 2 + 18446744073709551400#64) (thread : q 27 = G.thread)
    (thread' : r 27 = G.thread) :
    Leads G.p G.lib ⟨0x2f9d06#64, q, heap⟩
      (Returned G ⟨btcdRV64CheckPowBase, r, m⟩ [(r 2 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (some 9)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.sprintf _ _ _ [(a', 32), (b', 8 * v'), (a, 32), (b, 8 * v)] 2 with q heap
    ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .big b' u' v' y obj' words' (value'.same (by region) (by region)) few' (by region)
    · exact .big b u v x obj words (value.same (by region) (by region)) few (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

/-- A 32-bit argument may have anything in the high half of its register. -/
theorem flag_and (x : Word) {c : Nat} (small : c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& BitVec.ofNat 64 c = x &&& BitVec.ofNat 64 c := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases low : i < 32
  · simp [low, lt]
  · have none : (BitVec.ofNat 64 c).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (lt_of_lt_of_le small
        (Nat.pow_le_pow_right (by decide) (not_lt.mp low))), Bool.and_false]
    rw [none, Bool.and_false, Bool.and_false]

set_option maxRecDepth 65536 in
/-- checkProofOfWork gets a header, the limit and the flags. It checks the hash
if bit 1 of the flags is clear. -/
theorem leads_checkPow (rt : Runtime G) (big : BigLibrary G) (hashes : HashLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (work : Linked G.p BtcdWorkRV64.image m)
    (code : Linked G.p BtcdHeaderRV64.image m) (types : BtcdTypes S)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] (G.deep + 128 + 216) (8 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (head : HeaderAt G S (r 10) h) (max : BigAt G S (r 11) d len cap limit) :
    Leads G.p G.lib ⟨btcdRV64CheckPowBase, r, m⟩
      (Returned G ⟨btcdRV64CheckPowBase, r, m⟩ [(r 2 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (powVerdict limit h (r 12 &&& 2#64 == 0#64))) := by
  have flag := rt.flag
  have shown := head.shown
  have own := head.own
  have shown' := max.shown
  have own' := max.own
  have words := max.words
  have inner := max.inner
  have bits := head.bits
  go_start 216
  go_run
  go_call leads_compactToBig rt big jumps work types.bigInt types.word with q heap
    ⟨d₁, len₁, cap₁, fresh, fresh', obj, slice, one, value, few⟩
  rw [bitsOf_ofNat] at value
  have size₁ := value.size
  have sign₁ := value.sign
  have small : len₁ < 2 ^ 32 := lt_of_le_of_lt value.limbs.fit value.limbs.small
  by_cases low : compactBig h.bits ≤ 0
  · rw [powVerdict, ite_eq_left (.inl low)]
    go_run
    refine leads_branch (fun none => ?_) fun some => ?_
    · go_run 502
      refine leads_lowTarget rt jumps code types ?_ frame (by region) (by region) (by region)
        (by region) value few link ?_ ?_ ?_ thread ?_
      · go_state
      all_goals try simp only [↓readPut, readMemory]
    · have minus : compactBig h.bits < 0 := by
        refine lt_of_le_of_ne low fun zero => some ?_
        rw [value.zero_iff.mpr zero]
      rw [ite_eq_left minus] at sign₁
      go_run 502
      refine leads_lowTarget rt jumps code types ?_ frame (by region) (by region) (by region)
        (by region) value few link ?_ ?_ ?_ thread ?_
      · go_state
      all_goals try simp only [↓readPut, readMemory]
  · have some : ¬BitVec.ofNat 64 len₁ = 0#64 := fun zero => low (le_of_eq (value.zero_iff.mp (by
      have := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat] at this
      omega)))
    rw [ite_eq_right (by omega)] at sign₁
    go_run
    rw [ite_eq_right some]
    replace now := (now.input own').input inner
    have top_ : Big heap (r 11) d len cap limit := max.value.same
      (same_still (fun _ _ => rfl) still own') (same_still (fun _ _ => rfl) still inner)
    generalize at_ : q 10 = u at *
    go_run
    go_call big.cmp _ _ _ d₁ d len₁ cap₁ len cap (compactBig h.bits) limit with q heap order
    · exact value.same (by region) (by region)
    · exact top_.same (by region) (by region)
    replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
      value.same (by region) (by region)
    go_run
    refine leads_branch (fun above => ?_) fun below => ?_
    · rw [orderWord_pos] at above
      rw [powVerdict, ite_eq_left (.inr above)]
      refine leads_highTarget (a := u) rt jumps code types ?_ frame spill (by region) (by region)
        (by region) (by region) value few max link ?_ ?_ ?_ (by assumption) (by assumption)
        thread
      · go_state
      all_goals simp only [readMemory]
    rw [orderWord_pos] at below
    clear top_
    rw [powVerdict, ite_eq_right (not_or.mpr ⟨low, below⟩)]
    go_run
    rw [flag_and (c := 2) _ (by decide)]
    refine leads_branch (fun check => ?_) fun skip => ?_
    · go_run
      go_call hashes.headerHash _ _ _ h with q heap hash
      · simp only [readMemory]
        decide
      · simpa only [readMemory] using head
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      go_run 146
      go_copy heap
      replace hash : Symbolic.Bytes heap (r 2 + 18446744073709551480#64) h.hash.bytes :=
        fun i lt => (copy i (by simpa using lt)).trans (hash i lt)
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      clear copy
      go_run 228
      go_copy heap
      replace hash : Symbolic.Bytes heap (r 2 + 18446744073709551448#64) h.hash.bytes :=
        fun i lt => (copy i (by simpa using lt)).trans (hash i lt)
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      clear copy
      go_run
      go_call leads_hashToBig rt big jumps work types.bigInt with q heap
        ⟨d₂, len₂, cap₂, fresh₂, fresh₂', obj₂, slice₂, one₂, value₂, few₂⟩
      rw [number_hash hash] at value₂
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      generalize at₂ : q 10 = u₂ at *
      go_run
      go_call big.cmp _ _ _ d₂ d₁ len₂ cap₂ len₁ cap₁ (Consensus.Pow.hashToNat h.hash)
        (compactBig h.bits) with q heap order
      · exact value₂.same (by region) (by region)
      · exact value.same (by region) (by region)
      replace value₂ : Big heap u₂ d₂ len₂ cap₂ (Consensus.Pow.hashToNat h.hash) :=
        value₂.same (by region) (by region)
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      go_run
      refine leads_branch (fun above => ?_) fun below => ?_
      · rw [orderWord_pos] at above
        rw [ite_eq_left ⟨by simpa using check, above⟩]
        refine leads_highHash (a := u) (a' := u₂) rt jumps code types ?_ frame (by region)
          (by region) (by region) (by region) value few (by region) (by region) (by region)
          (by region) value₂ few₂ link ?_ ?_ ?_ (by assumption) (by assumption) thread
        · go_state
        all_goals simp only [readMemory]
      · rw [orderWord_pos] at below
        rw [ite_eq_right fun both => below both.2]
        go_run
        go_return
        exact .pass rfl rfl
    · go_run
      go_return
      rw [ite_eq_right (by simp [skip])]
      exact .pass rfl rfl

end BtcLean.Impl.ISA.RV64.Chain
