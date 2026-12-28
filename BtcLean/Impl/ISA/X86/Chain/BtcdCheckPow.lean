import BtcLean.Impl.ISA.RV64.Chain.Go.BigAt
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.RV64.Chain.PowVerdict
import BtcLean.Impl.ISA.X86.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.X86.Chain.BtcdHashToBig
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict

/-!
  # The proof-of-work check of btcd on x86-64

  checkProofOfWork decodes the target of a header and compares it with zero
  and with the limit of the network. Then it hashes the header and compares
  the hash with the target. A flag turns off the second part.

  The proof has one part for each error message.

  Checked claims:
  * `leads_checkPow`: the function returns the verdict `powVerdict`. By
    `powVerdict_eq_none_iff` it returns no error exactly for the headers that
    meet the proof-of-work rule.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BigAt Big Given Now copy_words orderWord_pos)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {a b a' b' d : Word} {len cap u v u' v' : Nat} {limit x y : Int} {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The error for a target that is not positive. -/
private theorem leads_lowTarget (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 128 + 224) (8 * G.fee))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 24)], 8 * G.fee, m⟩ (r 4 + 18446744073709551392#64)
      (G.deep + 128) [(r 4 + 18446744073709551392#64, 224), (r 4 + 8#64, 24)]
      [(b, 8 * v), (a, 32), (r 4 + 18446744073709551392#64, 224), (r 4 + 8#64, 24), (r 4, 8)] []
      (2 * G.fee) heap)
    (obj : Shown (reads G.p) 8 (a, 32)) (words : Shown (reads G.p) 8 (b, 8 * v))
    (one : Apart (a, 32) (r 4 + 18446744073709551392#64, 224))
    (two : Apart (b, 8 * v) (r 4 + 18446744073709551392#64, 224))
    (value : Big heap a b u v x) (few : v ≤ 64)
    (mid : Midway G 216 r m q heap)
    (at_ : q 0 = a) :
    Leads G.p G.lib ⟨0x7c9808#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CheckPowBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (some 8)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  xgo_resume 216
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(a, 32), (b, 8 * v)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .big b u v x obj words (value.same (by region) (by region)) few (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a target above the limit. -/
private theorem leads_highTarget (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 128 + 224) (8 * G.fee))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 24)], 8 * G.fee, m⟩ (r 4 + 18446744073709551392#64)
      (G.deep + 128) [(r 4 + 18446744073709551392#64, 224), (r 4 + 8#64, 24)]
      [(b, 8 * v), (a, 32), (r 4 + 18446744073709551392#64, 224), (r 4 + 8#64, 24), (r 4, 8)] []
      (2 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (obj : Shown (reads G.p) 8 (a, 32)) (words : Shown (reads G.p) 8 (b, 8 * v))
    (one : Apart (a, 32) (r 4 + 18446744073709551392#64, 224))
    (two : Apart (b, 8 * v) (r 4 + 18446744073709551392#64, 224))
    (value : Big heap a b u v x) (few : v ≤ 64) (max : BigAt G.base S (r 3) d len cap limit)
    (mid : Midway G 216 r m q heap)
    (slot : readLE heap (r 4 + 18446744073709551512#64) 8 = a)
    (slot' : readLE heap (r 4 + 16#64) 8 = r 3) :
    Leads G.p G.lib ⟨0x7c976c#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CheckPowBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (some 8)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have shown' := max.shown
  have own' := max.own
  have words' := max.words
  have inner := max.inner
  replace now := (now.input own').input inner
  xgo_resume 216
  have now' : Big heap (r 3) d len cap limit := max.value.same
    (same_still (fun _ _ => rfl) still own') (same_still (fun _ _ => rfl) still inner)
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(a, 32), (b, 8 * v), (r 3, 32), (d, 8 * cap)] 2 with q heap
    ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .big b u v x obj words (value.same (by region) (by region)) few (by region)
    · exact .big d len cap limit shown' words' (now'.same (by region) (by region)) max.few
        (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a hash above the target. -/
private theorem leads_highHash (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 128 + 224) (8 * G.fee))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 24)], 8 * G.fee, m⟩ (r 4 + 18446744073709551392#64)
      (G.deep + 128) [(r 4 + 18446744073709551392#64, 224), (r 4 + 8#64, 24)]
      [(b', 8 * v'), (a', 32), (b, 8 * v), (a, 32), (r 4 + 18446744073709551392#64, 224),
        (r 4 + 8#64, 24), (r 4, 8)] [] (2 * G.fee) heap)
    (obj : Shown (reads G.p) 8 (a, 32)) (words : Shown (reads G.p) 8 (b, 8 * v))
    (one : Apart (a, 32) (r 4 + 18446744073709551392#64, 224))
    (two : Apart (b, 8 * v) (r 4 + 18446744073709551392#64, 224))
    (value : Big heap a b u v x) (few : v ≤ 64)
    (obj' : Shown (reads G.p) 8 (a', 32)) (words' : Shown (reads G.p) 8 (b', 8 * v'))
    (one' : Apart (a', 32) (r 4 + 18446744073709551392#64, 224))
    (two' : Apart (b', 8 * v') (r 4 + 18446744073709551392#64, 224))
    (value' : Big heap a' b' u' v' y) (few' : v' ≤ 64)
    (mid : Midway G 216 r m q heap)
    (slot : readLE heap (r 4 + 18446744073709551512#64) 8 = a)
    (slot' : readLE heap (r 4 + 18446744073709551504#64) 8 = a') :
    Leads G.p G.lib ⟨0x7c96d7#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CheckPowBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (some 9)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  xgo_resume 216
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(a', 32), (b', 8 * v'), (a, 32), (b, 8 * v)] 2 with q heap
    ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .big b' u' v' y obj' words' (value'.same (by region) (by region)) few' (by region)
    · exact .big b u v x obj words (value.same (by region) (by region)) few (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

/-- The code tests bit 1 of the flags with BT. -/
private theorem flag_bit (x : Word) :
    (BitVec.setWidth 32 x).getLsbD 1 = true ↔ ¬(x &&& 2#64 == 0#64) = true := by
  rw [show 2#64 = BitVec.twoPow 64 1 from rfl, BitVec.and_twoPow, BitVec.getLsbD_setWidth]
  cases x.getLsbD 1 <;> decide

set_option maxRecDepth 65536 in
/-- checkProofOfWork gets a header, the limit and the flags. It checks the hash
if bit 1 of the flags is clear. -/
theorem leads_checkPow (rt : Runtime G) (big : BigLibrary G) (hashes : HashLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image m)
    (code : Linked G.p BtcdHeaderAMD64.image m) (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 128 + 224) (8 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (head : HeaderAt G S (r 0) h) (max : BigAt G.base S (r 3) d len cap limit) :
    Leads G.p G.lib ⟨btcdAMD64CheckPowBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CheckPowBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (8 * G.fee) fun q heap =>
        RuleVerdict G m heap q (powVerdict limit h (r 1 &&& 2#64 == 0#64))) := by
  have flag := rt.flag
  have shown := head.shown
  have own := head.own
  have shown' := max.shown
  have own' := max.own
  have words := max.words
  have inner := max.inner
  have bits := head.bits
  xgo_start 216
  xgo_run
  xgo_call leads_compactToBig rt big work types.bigInt types.word with q heap
    ⟨d₁, len₁, cap₁, fresh, fresh', obj, slice, one, value, few⟩
  rw [narrow_ofNat, wide_small (UInt32.toNat_lt _), bitsOf_ofNat] at value
  have size₁ := value.size
  have sign₁ := value.sign
  have small : len₁ < 2 ^ 32 := lt_of_le_of_lt value.limbs.fit value.limbs.small
  by_cases low : compactBig h.bits ≤ 0
  · rw [powVerdict, ite_eq_left (.inl low)]
    xgo_run
    refine leads_branch (fun none => ?_) fun some => ?_
    · xgo_run 584
      refine leads_lowTarget rt code types ready ?_ (by region) (by region) (by region)
        (by region) value few ?_ ?_
      · go_state
      · xgo_midway
      all_goals try simp only [↓readPut]
    · have minus : compactBig h.bits < 0 := by
        refine lt_of_le_of_ne low fun zero => some ?_
        rw [value.zero_iff.mpr zero]
      rw [ite_eq_left minus] at sign₁
      xgo_run 584
      refine leads_lowTarget rt code types ready ?_ (by region) (by region) (by region)
        (by region) value few ?_ ?_
      · go_state
      · xgo_midway
      all_goals try simp only [↓readPut]
  · have some : ¬BitVec.ofNat 64 len₁ = 0#64 := fun zero => low (le_of_eq (value.zero_iff.mp (by
      have := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat] at this
      omega)))
    rw [ite_eq_right (by omega)] at sign₁
    xgo_run
    rw [ite_eq_right some]
    replace now := (now.input own').input inner
    have top_ : Big heap (r 3) d len cap limit := max.value.same
      (same_still (fun _ _ => rfl) still own') (same_still (fun _ _ => rfl) still inner)
    generalize at_ : q 0 = u at *
    xgo_run
    xgo_call big.cmp _ _ _ _ _ d₁ d len₁ cap₁ len cap (compactBig h.bits) limit with q heap order
    · exact value.same (by region) (by region)
    · exact top_.same (by region) (by region)
    replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
      value.same (by region) (by region)
    xgo_run
    refine leads_branch (fun above => ?_) fun below => ?_
    · rw [orderWord_pos] at above
      rw [powVerdict, ite_eq_left (.inr above)]
      refine leads_highTarget (a := u) rt code types ready ?_ spill (by region) (by region)
        (by region) (by region) value few max ?_ ?_ ?_
      · go_state
      · xgo_midway
      all_goals simp only [readMemory]
    rw [orderWord_pos] at below
    clear top_
    rw [powVerdict, ite_eq_right (not_or.mpr ⟨low, below⟩)]
    xgo_run
    refine leads_branch (fun skip => ?_) fun check => ?_
    · rw [flag_bit] at skip
      xgo_run
      xgo_return
      rw [ite_eq_right fun both => skip both.1]
      exact .pass rfl rfl
    · rw [flag_bit, not_not] at check
      xgo_run
      xgo_call hashes.headerHash _ _ _ _ _ h with q heap hash
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      xgo_run
      refine leads_have (fun heap => Symbolic.Bytes heap (r 4 + 18446744073709551440#64)
        h.hash.bytes) (fun i lt => (copy_words (n := 4) (fun k less => ?_) i
          (by simpa using lt)).trans (hash i lt)) fun hash => ?_
      · clear * - less frame
        interval_cases k <;> simp only [Nat.mul_zero, Nat.reduceMul, readMemory, BitVec.add_zero,
          BitVec.add_assoc, addLiterals]
      xgo_call leads_hashToBig rt big work types.bigInt with q heap
        ⟨d₂, len₂, cap₂, fresh₂, fresh₂', obj₂, slice₂, one₂, value₂, few₂⟩
      rw [number_hash hash] at value₂
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      generalize at₂ : q 0 = u₂ at *
      xgo_run
      xgo_call big.cmp _ _ _ _ _ d₂ d₁ len₂ cap₂ len₁ cap₁ (Consensus.Pow.hashToNat h.hash)
        (compactBig h.bits) with q heap order
      · exact value₂.same (by region) (by region)
      · exact value.same (by region) (by region)
      replace value₂ : Big heap u₂ d₂ len₂ cap₂ (Consensus.Pow.hashToNat h.hash) :=
        value₂.same (by region) (by region)
      replace value : Big heap u d₁ len₁ cap₁ (compactBig h.bits) :=
        value.same (by region) (by region)
      xgo_run
      refine leads_branch (fun above => ?_) fun below => ?_
      · rw [orderWord_pos] at above
        rw [ite_eq_left ⟨check, above⟩]
        refine leads_highHash (a := u) (a' := u₂) rt code types ready ?_ (by region)
          (by region) (by region) (by region) value few (by region) (by region) (by region)
          (by region) value₂ few₂ ?_ ?_ ?_
        · go_state
        · xgo_midway
        all_goals simp only [readMemory]
      · rw [orderWord_pos] at below
        rw [ite_eq_right fun both => below both.2]
        xgo_run
        xgo_return
        exact .pass rfl rfl

end BtcLean.Impl.ISA.X86.Chain
