import BtcLean.Impl.ISA.RV64.CoreSecp.Bytes
import BtcLean.Impl.ISA.RV64.CoreSecp.GeSetXo
import BtcLean.Impl.ISA.RV64.CoreSecp.Memcpy
import BtcLean.Impl.ISA.RV64.CoreSecp.Storage
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Parse
import BtcLean.Impl.ISA.Secp.Program

/-!
  # The x-only public key parser in Core on RV64

  Checked claims:
  * The linked function `secp256k1_xonly_pubkey_parse` computes `liftX`: it writes the stored
    form of the point and returns 1, or it writes zero bytes and returns 0.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Secp256k1

set_option maxRecDepth 100000

/-- The function `secp256k1_xonly_pubkey_parse`. -/
def xonlyPubkeyParse : Function where
  entry := 0x6b1c94
  number := 45
  objects := [{ reg := 12, words := 4, align := 1, read := true, written := false },
    { reg := 11, words := 8, align := 1, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 132
  result := some 10
  kept := saved
  code := xonlyPubkeyParseCode
  pools := [⟨0, 0x9b9b48, [.const 0xffffefffffc2e]⟩,
    ⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [fill64, feImplSetB32Mod.toCallee, geSetXoVar.toCallee, pubkeySave.toCallee]
  joins := [(7019754, 7019790), (7019786, 7019790), (7019828, 7019790)]

read_function xonlyPubkeyParse 4000

private def parseLinks : List Link :=
  [.call 52 [.const 0, .const 64] 0 (nodes [4, 5, 6, 7, 8, 9, 10, 11]),
    .call 7 (nodes [0, 1, 2, 3]) 0 (five 12),
    .call 28 (five 12 ++ [.const 0]) 0 (five 20 ++ five 25 ++ nodes [30, 31]),
    .call 39 (five 20 ++ five 25 ++ nodes [30]) 0
      (five 33 ++ five 38 ++ nodes [43, 44, 45, 46, 47, 48, 49, 50, 51]),
    .call 28 (five 12 ++ [.const 0]) 0 (five 77 ++ five 82 ++ nodes [87, 88]),
    .call 39 (five 77 ++ five 82 ++ nodes [87]) 0
      (five 90 ++ five 95 ++ nodes [100, 101, 102, 103, 104, 105, 106, 107, 108])]

private theorem outs_parse : xonlyPubkeyParse.extract.outs =
    nodes [139, 140, 141, 142, 143, 144, 145, 146] ++ [.node 138] := by decide +kernel

private theorem parseSteps : Extract.programmed xonlyPubkeyParse.extract
    [2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1] 146 parseLinks [] [] [] = true := by
  decide +kernel

private theorem parsePicks :
    Link.picks xonlyPubkeyParse.extract.ops 146 (.node 32) [.const 0] [.const 1] [.node 52] ∧
Link.picks xonlyPubkeyParse.extract.ops 146 (.node 32) (nodes [4, 5, 6, 7, 8, 9, 10, 11]) (nodes
        [44, 45, 46, 47, 48, 49, 50, 51]) (nodes [64, 65, 66, 67, 68, 69, 70, 71]) ∧
      Link.picks xonlyPubkeyParse.extract.ops 146 (.node 89) [.const 0] [.const 1] [.node 109] ∧
Link.picks xonlyPubkeyParse.extract.ops 146 (.node 89) (nodes [4, 5, 6, 7, 8, 9, 10, 11]) (nodes
        [101, 102, 103, 104, 105, 106, 107, 108]) (nodes [121, 122, 123, 124, 125, 126, 127, 128]) ∧
      Link.picks xonlyPubkeyParse.extract.ops 146 (.node 76) [.node 109] [.const 0] [.node 129] ∧
Link.picks xonlyPubkeyParse.extract.ops 146 (.node 76) (nodes [121, 122, 123, 124, 125, 126, 127,
        128]) (nodes [4, 5, 6, 7, 8, 9, 10, 11]) (nodes [130, 131, 132, 133, 134, 135, 136, 137]) ∧
      Link.picks xonlyPubkeyParse.extract.ops 146 (.node 19) [.node 129] [.node 52] [.node 138] ∧
Link.picks xonlyPubkeyParse.extract.ops 146 (.node 19) (nodes [130, 131, 132, 133, 134, 135, 136,
        137]) (nodes [64, 65, 66, 67, 68, 69, 70, 71]) (nodes [139, 140, 141, 142, 143, 144, 145,
        146]) := by decide +kernel

private theorem parseOps :
    operationAt xonlyPubkeyParse.extract.ops 146 17 =
        some (.binary .and (.node 15) (.node 14)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 18 =
        some (.binary .and (.node 17) (.node 13)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 19 =
        some (.binary .equal (.const 0xfffffffffffff) (.node 18)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 32 =
        some (.binary .equal (.node 31) (.const 0)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 72 =
        some (.binary .add (.node 16) (.const 0xffff000000000001)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 73 =
        some (.binary .less (.node 72) (.const 1)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 74 =
        some (.binary .less (.const 0xffffefffffc2e) (.node 12)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 75 =
        some (.binary .and (.node 73) (.node 74)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 76 =
        some (.binary .equal (.node 75) (.const 0)) ∧
      operationAt xonlyPubkeyParse.extract.ops 146 89 =
        some (.binary .equal (.node 88) (.const 0)) := by decide +kernel

private theorem single {c : Prop} [Decidable c] {x y z : Word}
    (h : [z] = if c then [x] else [y]) : z = if c then x else y := by
  split at h <;> split <;> first | exact List.head_eq_of_cons_eq h | contradiction

/-- The function parses an x-only public key. -/
theorem xonlyPubkeyParse_parses {F : Calls} (calls : FieldCalls F) (fills : Fills (F 52))
    (reads : ReadsElement (F 7)) (lifts : LiftsX (F 28)) (writes : WritesStorage (F 39)) :
    ParsesXOnly (xonlyPubkeyParse.extract.eval F) := by
  intro a size
  have fit : Within a [2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1] := Within.of_length size
  obtain ⟨w, trace, steps, -, -⟩ := Extract.program parseSteps calls fit
  have zeroed := steps _ (.head _)
  have readIn := steps _ (.tail _ (.head _))
  have lifted := steps _ (.tail _ (.tail _ (.head _)))
  have saved := steps _ (.tail _ (.tail _ (.tail _ (.head _))))
  have lifted' := steps _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have saved' := steps _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  simp only [Link.Holds] at zeroed readIn lifted saved lifted' saved'
  have chosen {i : Nat} {x y z : List Operand}
      (h : Link.picks xonlyPubkeyParse.extract.ops 146 (.node i) x y z = true) :
      z.map (·.of w) = if w i = 0 then y.map (·.of w) else x.map (·.of w) := pick_words trace h
  have code : [w 52] =
      if w 32 = 0 then [1]
      else [0] :=
    chosen parsePicks.1
  have data : (nodes [64, 65, 66, 67, 68, 69, 70, 71]).map (·.of w) =
      if w 32 = 0 then (nodes [44, 45, 46, 47, 48, 49, 50, 51]).map (·.of w)
      else (nodes [4, 5, 6, 7, 8, 9, 10, 11]).map (·.of w) :=
    chosen parsePicks.2.1
  have code' : [w 109] =
      if w 89 = 0 then [1]
      else [0] :=
    chosen parsePicks.2.2.1
  have data' : (nodes [121, 122, 123, 124, 125, 126, 127, 128]).map (·.of w) =
      if w 89 = 0 then (nodes [101, 102, 103, 104, 105, 106, 107, 108]).map (·.of w)
      else (nodes [4, 5, 6, 7, 8, 9, 10, 11]).map (·.of w) :=
    chosen parsePicks.2.2.2.1
  have inner : [w 129] =
      if w 76 = 0 then [0]
      else [w 109] :=
    chosen parsePicks.2.2.2.2.1
  have inner' : (nodes [130, 131, 132, 133, 134, 135, 136, 137]).map (·.of w) =
      if w 76 = 0 then (nodes [4, 5, 6, 7, 8, 9, 10, 11]).map (·.of w)
      else (nodes [121, 122, 123, 124, 125, 126, 127, 128]).map (·.of w) :=
    chosen parsePicks.2.2.2.2.2.1
  have outer : [w 138] =
      if w 19 = 0 then [w 52]
      else [w 129] :=
    chosen parsePicks.2.2.2.2.2.2.1
  have outer' : (nodes [139, 140, 141, 142, 143, 144, 145, 146]).map (·.of w) =
      if w 19 = 0 then (nodes [64, 65, 66, 67, 68, 69, 70, 71]).map (·.of w)
      else (nodes [130, 131, 132, 133, 134, 135, 136, 137]).map (·.of w) :=
    chosen parsePicks.2.2.2.2.2.2.2
  have input : (nodes [0, 1, 2, 3]).map (·.of w) = a := by
    change [w 0, w 1, w 2, w 3] = a
    conv =>
      rhs
      rw [arguments trace, size]
    rfl
  -- the element from the bytes
  obtain ⟨tightly, value⟩ := reads a size
  have x : (five 12).map (·.of w) = Secp.row (F 7) 5 a := by
    rw [readIn, input, Secp.row, List.range_eq_range']
    rfl
  rw [← x] at tightly value
  let point := (five 12).map (·.of w) ++ [(0 : Word)]
  let ge := Secp.row (F 28) 11 point
  have zeros : (nodes [4, 5, 6, 7, 8, 9, 10, 11]).map (·.of w) = List.replicate 8 0 := by
    rw [zeroed]
    change [F 52 [0, 64] 0, F 52 [0, 64] 1, F 52 [0, 64] 2, F 52 [0, 64] 3, F 52 [0, 64] 4,
      F 52 [0, 64] 5, F 52 [0, 64] 6, F 52 [0, 64] 7] = _
    rw [fills 0 (by decide), fills 1 (by decide), fills 2 (by decide), fills 3 (by decide),
      fills 4 (by decide), fills 5 (by decide), fills 6 (by decide), fills 7 (by decide)]
    rfl
  -- the two copies of the call of the point reader and the saver
  have lift (z : List Operand) (flag : Nat)
      (h : z.map (·.of w) ++ [w flag] = (List.range' 0 12).map (F 28 point)) :
      z.length = 11 → z.map (·.of w) = ge ∧ w flag = F 28 point 11 := by
    intro len
    have := List.append_inj (h.trans (show _ = ge ++ [F 28 point 11] by rfl))
      (by simp [len, ge, Secp.row])
    exact ⟨this.1, List.head_eq_of_cons_eq this.2⟩
  have first := lift (five 20 ++ five 25 ++ nodes [30]) 31 lifted rfl
  have second := lift (five 77 ++ five 82 ++ nodes [87]) 88 lifted' rfl
  have store (z : List Operand) (from_ : List Operand) (from' : from_.map (·.of w) = ge)
      (h : z.map (·.of w) = (List.range' 0 19).map (F 39 (from_.map (·.of w)))) :
      z.map (·.of w) = Secp.row (F 39) 19 ge := by
    rw [h, from', Secp.row, List.range_eq_range']
  have stored := store _ _ first.1 saved
  have stored' := store _ _ second.1 saved'
  have bytes : (nodes [44, 45, 46, 47, 48, 49, 50, 51]).map (·.of w) =
      (Secp.row (F 39) 19 ge).drop 11 := congrArg (List.drop 11) stored
  have bytes' : (nodes [101, 102, 103, 104, 105, 106, 107, 108]).map (·.of w) =
      (Secp.row (F 39) 19 ge).drop 11 := congrArg (List.drop 11) stored'
  -- the flags
  have equals {i : Nat} {x y : Operand}
      (h : operationAt xonlyPubkeyParse.extract.ops 146 i = some (.binary .equal x y))
      (le : i ≤ 146) : w i = if x.of w = y.of w then 1 else 0 :=
    (trace.step h le).trans (equal_apply _ _)
  have less {i : Nat} {x y : Operand}
      (h : operationAt xonlyPubkeyParse.extract.ops 146 i = some (.binary .less x y))
      (le : i ≤ 146) : w i = if (x.of w).toNat < (y.of w).toNat then 1 else 0 :=
    (trace.step h le).trans (less_apply _ _)
  have failed : w 32 = if F 28 point 11 = 0 then 1 else 0 := by
    rw [← first.2]
    exact equals parseOps.2.2.2.1 (by omega)
  have failed' : w 89 = if F 28 point 11 = 0 then 1 else 0 := by
    rw [← second.2]
    exact equals parseOps.2.2.2.2.2.2.2.2.2 (by omega)
  -- the limb test
  have mid : w 19 = if 0xfffffffffffff = w 15 &&& w 14 &&& w 13 then 1 else 0 := by
    have one : w 17 = w 15 &&& w 14 := trace.step parseOps.1 (by omega)
    have two : w 18 = w 17 &&& w 13 := trace.step parseOps.2.1 (by omega)
    rw [← one, ← two]
    exact equals parseOps.2.2.1 (by omega)
  have s72 : w 72 = w 16 + 0xffff000000000001#64 := by
    rw [trace.step parseOps.2.2.2.2.1 (by omega)]
    simp only [Operation.of, Binary.apply, Operand.of]
  have s73 : w 73 = if (w 72).toNat < 1 then 1 else 0 :=
    less parseOps.2.2.2.2.2.1 (by omega)
  have s74 : w 74 = if 0xffffefffffc2e < (w 12).toNat then 1 else 0 :=
    less parseOps.2.2.2.2.2.2.1 (by omega)
  have s75 : w 75 = w 73 &&& w 74 := trace.step parseOps.2.2.2.2.2.2.2.1 (by omega)
  have s76 : w 76 = if w 75 = 0 then 1 else 0 := equals parseOps.2.2.2.2.2.2.2.2.1 (by omega)
  have large : fieldPrime ≤ element ((five 12).map (·.of w)) ↔ w 19 ≠ 0 ∧ w 76 = 0 := by
    have low : w 19 ≠ 0 ↔ w 15 &&& w 14 &&& w 13 = 0xfffffffffffff := by
      rw [mid]
      by_cases h : (0xfffffffffffff : Word) = w 15 &&& w 14 &&& w 13
      · rw [ite_eq_left h]
        exact iff_of_true (by decide) h.symm
      · rw [ite_eq_right h]
        exact iff_of_false (by decide) fun eq => h eq.symm
    have high : w 76 = 0 ↔ w 16 = 0xffffffffffff ∧ 0xffffefffffc2e < (w 12).toNat := by
      have small : (w 72).toNat < 1 ↔ w 16 = 0xffffffffffff := by
        rw [s72, Nat.lt_one_iff, ← top_saturated]
        exact BitVec.toNat_inj (y := 0)
      rw [← small, s76, s75, s73, s74]
      by_cases one : (w 72).toNat < 1 <;> by_cases two : 0xffffefffffc2e < (w 12).toNat <;>
        simp [one, two]
    rw [low, high]
    exact element_large (l0 := w 12) (l1 := w 13) (l2 := w 14) (l3 := w 15) (l4 := w 16) tightly
  -- the results
  have results : Secp.row (xonlyPubkeyParse.extract.eval F) 8 a =
        (nodes [139, 140, 141, 142, 143, 144, 145, 146]).map (·.of w) ∧
      xonlyPubkeyParse.extract.eval F a 8 = w 138 := by
    have result := trace.result
    rw [Extract.result, outs_parse] at result
    exact ⟨congrArg (List.take 8) result, congrArg (·.getD 8 0) result⟩
  rw [results.1, results.2]
  have o1 := single code
  have o3 := single code'
  have o5 := single inner
  have o7 := single outer
  have none_ : fieldPrime ≤ element ((five 12).map (·.of w)) ∨ F 28 point 11 = 0 →
      w 138 = 0 ∧ (nodes [139, 140, 141, 142, 143, 144, 145, 146]).map (·.of w) =
        List.replicate 8 0 := by
    rintro (big | flag)
    · obtain ⟨one, two⟩ := large.mp big
      refine ⟨?_, ?_⟩
      · exact o7.trans ((ite_eq_right one).trans (o5.trans (ite_eq_left two)))
      · exact outer'.trans ((ite_eq_right one).trans
          ((inner'.trans (ite_eq_left two)).trans zeros))
    · have off : w 32 ≠ 0 := by rw [failed, ite_eq_left flag]; decide
      have off' : w 89 ≠ 0 := by rw [failed', ite_eq_left flag]; decide
      have first0 : w 52 = 0 := o1.trans (ite_eq_right off)
      have copy0 : w 109 = 0 := o3.trans (ite_eq_right off')
      have second0 : w 129 = 0 := by
        rw [o5, copy0]
        exact ite_self _
      refine ⟨?_, ?_⟩
      · rw [o7, first0, second0]
        exact ite_self _
      · have one := (data.trans (ite_eq_right off)).trans zeros
        have two := (data'.trans (ite_eq_right off')).trans zeros
        have three := inner'.trans ((congrArg (ite (w 76 = 0) _) two).trans
          ((congrArg (ite (w 76 = 0) · _) zeros).trans (ite_self _)))
        exact outer'.trans ((congrArg (ite (w 19 = 0) · _) one).trans
          ((congrArg (ite (w 19 = 0) _) three).trans (ite_self _)))
  have some_ : element ((five 12).map (·.of w)) < fieldPrime → F 28 point 11 = 1 →
      w 138 = 1 ∧ (nodes [139, 140, 141, 142, 143, 144, 145, 146]).map (·.of w) =
        (Secp.row (F 39) 19 ge).drop 11 := by
    intro small flag
    have on : w 32 = 0 := by rw [failed, flag]; rfl
    have on' : w 89 = 0 := by rw [failed', flag]; rfl
    have first1 : w 52 = 1 := o1.trans (ite_eq_left on)
    have copy1 : w 109 = 1 := o3.trans (ite_eq_left on')
    by_cases one : w 19 = 0
    · exact ⟨o7.trans ((ite_eq_left one).trans first1),
        outer'.trans ((ite_eq_left one).trans ((data.trans (ite_eq_left on)).trans bytes))⟩
    · have two : w 76 ≠ 0 := fun h => Nat.not_le.mpr small (large.mpr ⟨one, h⟩)
      exact ⟨o7.trans ((ite_eq_right one).trans (o5.trans ((ite_eq_right two).trans copy1))),
        outer'.trans ((ite_eq_right one).trans ((inner'.trans (ite_eq_right two)).trans
          ((data'.trans (ite_eq_left on')).trans bytes')))⟩
  have lifting := lifts.even (x := (five 12).map (·.of w)) rfl
    (within_le tightly (by simp [tight, magnitude]))
  rw [← value]
  by_cases big : fieldPrime ≤ element ((five 12).map (·.of w))
  · rw [liftX_eq_none_of_le big]
    exact none_ (.inl big)
  have small := Nat.lt_of_not_le big
  rw [Nat.mod_eq_of_lt small] at lifting
  rcases h : liftX (element ((five 12).map (·.of w))) with _ | P
  · rw [h] at lifting ⊢
    exact none_ (.inr lifting)
  · rw [h] at lifting ⊢
    obtain ⟨flag, point'⟩ := lifting
    obtain ⟨y, rfl, curved⟩ := liftX_affine h
    obtain ⟨answer, bytes⟩ := some_ small flag
    refine ⟨answer, ?_⟩
    rw [Point.toMathlib_affine curved] at point'
    obtain ⟨bounded, coordinates⟩ := point'
    have finite : ge.getD 10 0 = 0 := by
      by_contra other
      rw [ite_eq_right other] at coordinates
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ coordinates
    rw [ite_eq_left finite] at coordinates
    obtain ⟨_, same⟩ := coordinates
    injection same with first_ second_
    have loose : Within ge (magnitude 32 ++ magnitude 32 ++ [2 ^ 64 - 1]) :=
      within_le bounded (by simp [geBounds, magnitude])
    obtain ⟨-, xs, ys⟩ := writes ge loose
    have residue {n m : Nat} (lt : m < fieldPrime) (h : (m : Fp) = (n : Fp)) :
        n % fieldPrime = m :=
      ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h).symm.trans (Nat.mod_eq_of_lt lt)
    refine ⟨?_, ?_⟩
    · rw [bytes]
      exact xs.trans (residue small first_)
    · rw [bytes, List.drop_drop]
      exact ys.trans (residue ((Point.onCurve_affine_iff _ _).mp curved).2.1 second_)

end BtcLean.Impl.ISA.RV64.CoreSecp
