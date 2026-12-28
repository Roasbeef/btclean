import BtcLean.Impl.ISA.RV64.CoreSecp.Bytes
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldMultiply
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldZero
import BtcLean.Impl.ISA.RV64.CoreSecp.GeSetXo
import BtcLean.Impl.ISA.RV64.CoreSecp.Memcpy
import BtcLean.Impl.ISA.RV64.CoreSecp.Storage
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Parse
import BtcLean.Impl.ISA.Secp.Program

/-!
  # The public key parser in Core on RV64

  The compiler merges the branches of this function only at its end, so the symbolic run has many
  copies of the same code. Each check below covers one copy.

  Checked claims:
  * The linked function `secp256k1_ec_pubkey_parse` computes `publicKey`: it writes the stored
    form of the point and returns 1, or it writes zero bytes and returns 0.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Secp256k1

set_option maxRecDepth 100000
set_option exponentiation.threshold 520

/-- The function `secp256k1_ec_pubkey_parse`. -/
def ecPubkeyParse : Function where
  entry := 0x6afcd4
  number := 38
  objects := [{ reg := 12, words := 0, tail := 1, align := 1, read := true, written := false },
    { reg := 12, offset := 1, words := 8, align := 1, read := true, written := false },
    { reg := 11, words := 8, align := 1, read := false, written := true }]
  scalars := [13]
  sp := 2
  frame := 664
  result := some 10
  kept := saved
  code := ecPubkeyParseCode
  pools := [⟨0, 0x9b9b48, [.const 0xffffefffffc2e]⟩,
    ⟨0, 0x9b9c70, [.const 0x3ffffbfffff0c3]⟩,
    ⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [fill64, feImplSetB32Mod.toCallee, geSetXoVar.toCallee, pubkeySave.toCallee,
    feSqrInner.toCallee, feMulInnerSame.toCallee, feImplNormalizesToZero.toCallee]
  joins := [(7011606, 7011644), (7011614, 7011644), (7011624, 7011644), (7011638, 7011644),
    (7011704, 7011644), (7011736, 7011644), (7011770, 7011644), (7011800, 7011644),
    (7011856, 7011644), (7011868, 7011644), (7011976, 7011644), (7012006, 7011644),
    (7012044, 7011644), (7012078, 7011644), (7012100, 7011644)]

read_function ecPubkeyParse 4000

/-- The result words from number `n` on. -/
private def span (n k : Nat) : List Operand := nodes (List.range' n k)

/-- Word `i` of the run is the result of this operation. -/
private noncomputable def isOp (i : Nat) (op : Operation) : Bool :=
  decide (operationAt ecPubkeyParse.extract.ops 1848 i = some op) && Nat.ble i 1848

/-- The words from `j` on are the results of a call. -/
private noncomputable def isCall (f : Nat) (x z : List Operand) : Bool :=
  Link.ops ecPubkeyParse.extract.ops 1848 (.call f x) 0 z

/-- The words `z` are `x` or `y`, as the word `c` tells. -/
private noncomputable def isPick (c : Nat) (x y z : List Operand) : Bool :=
  Link.picks ecPubkeyParse.extract.ops 1848 (.node c) x y z

private def zeros : List Operand := span 10 8

private def point (xb yb : Nat) : List Operand := five xb ++ five yb ++ [.const 0]

/-- One copy of the test of the curve equation and of the saving of the point. -/
private noncomputable def unitAt (b xb yb : Nat) : Bool :=
  isCall 1 (five yb) (five b) && isCall 1 (five xb) (five (b + 5)) &&
  isCall 0 (five (b + 5) ++ five xb) (five (b + 10)) &&
  isOp (b + 15) (.binary .add (.node (b + 10)) (.const 0x3ffffbfffff0c3)) &&
  isOp (b + 16) (.binary .add (.node (b + 11)) (.const 0x3ffffffffffffc)) &&
  isOp (b + 17) (.binary .add (.node (b + 12)) (.const 0x3ffffffffffffc)) &&
  isOp (b + 18) (.binary .add (.node (b + 13)) (.const 0x3ffffffffffffc)) &&
  isOp (b + 19) (.binary .add (.node (b + 14)) (.const 0x3fffffffffffc)) &&
  isOp (b + 20) (.binary .sub (.node (b + 15)) (.node b)) &&
  isOp (b + 21) (.binary .sub (.node (b + 16)) (.node (b + 1))) &&
  isOp (b + 22) (.binary .sub (.node (b + 17)) (.node (b + 2))) &&
  isOp (b + 23) (.binary .sub (.node (b + 18)) (.node (b + 3))) &&
  isOp (b + 24) (.binary .sub (.node (b + 19)) (.node (b + 4))) &&
  isCall 5 (five (b + 20)) [.node (b + 25)] &&
  isOp (b + 26) (.binary .equal (.node (b + 25)) (.const 0)) &&
  isCall 39 (point xb yb) (span (b + 27) 19) &&
  isPick (b + 26) ([.const 0] ++ point xb yb ++ zeros) ([.const 1] ++ span (b + 27) 19)
    (span (b + 46) 20)

/-- One copy of the check of an uncompressed key after its range tests: the header test, the curve
test, and the parity test for a hybrid key. -/
private noncomputable def quarterAt (q xb yb : Nat) : Bool :=
  isOp (q - 5) (.binary .add (.node 0) (.const 0xfffffffffffffffa)) &&
  isOp (q - 4) (.binary .left (.node (q - 5)) (.const 32)) &&
  isOp (q - 3) (.binary .rightSigned (.node (q - 4)) (.const 32)) &&
  isOp (q - 2) (.binary .and (.node (q - 3)) (.const 255)) &&
  isOp (q - 1) (.binary .less (.const 1) (.node (q - 2))) &&
  unitAt q xb yb &&
  isOp (q + 66) (.binary .add (.node 0) (.const 0xfffffffffffffff9)) &&
  isOp (q + 67) (.binary .less (.node (q + 66)) (.const 1)) &&
  isOp (q + 68) (.binary .and (.node yb) (.const 1)) &&
  isOp (q + 69) (.binary .equal (.node (q + 67)) (.node (q + 68))) &&
  unitAt (q + 70) xb yb &&
  isPick (q + 69) (span (q + 116) 20) ([.const 0] ++ point xb yb ++ zeros) (span (q + 136) 20) &&
  isPick (q - 1) (span (q + 46) 20) (span (q + 136) 20) (span (q + 156) 20)

/-- The test if the limbs from `yb` on are not below the field prime. The word `m` and the word `p`
have its two parts. -/
private noncomputable def overAt (yb m a l0 l1 : Nat) : Bool :=
  isOp (m - 2) (.binary .and (.node (yb + 3)) (.node (yb + 2))) &&
  isOp (m - 1) (.binary .and (.node (m - 2)) (.node (yb + 1))) &&
  isOp m (.binary .equal (.const 0xfffffffffffff) (.node (m - 1))) &&
  isOp a (.binary .add (.node (yb + 4)) (.const 0xffff000000000001)) &&
  isOp l0 (.binary .less (.node a) (.const 1)) &&
  isOp l1 (.binary .less (.const 0xffffefffffc2e) (.node yb)) &&
  isOp (a + 3) (.binary .and (.node l0) (.node l1)) &&
  isOp (a + 4) (.binary .equal (.node (a + 3)) (.const 0))

/-- A flag and eight words from the two ways of a choice. -/
private noncomputable def choiceAt (c : Nat) (x y : List Operand) (s : Nat) : Bool :=
  isPick c x y (.node s :: span (s + 1) 8)

private def none9 : List Operand := .const 0 :: zeros

private def quarterResult (q : Nat) : List Operand := .node (q + 156) :: span (q + 168) 8

private def ninth (s : Nat) : List Operand := .node s :: span (s + 1) 8

/-- The part for one `x` that passed its range test: the reading of `y`, its range test and the
check. -/
private noncomputable def rowAt (xb yb : Nat) : Bool :=
  isCall 7 (nodes [5, 6, 7, 8]) (five yb) &&
  overAt yb (yb + 7) (yb + 189) (yb + 191) (yb + 190) &&
  quarterAt (yb + 13) xb yb && quarterAt (yb + 199) xb yb &&
  choiceAt (yb + 193) (quarterResult (yb + 199)) none9 (yb + 375) &&
  choiceAt (yb + 7) (ninth (yb + 375)) (quarterResult (yb + 13)) (yb + 384)

/-- The part for an uncompressed key with `x` in the limbs from `xb` on. -/
private noncomputable def groupAt (xb : Nat) : Bool :=
  isCall 7 (nodes [1, 2, 3, 4]) (five xb) &&
  overAt xb (xb + 7) (xb + 401) (xb + 402) (xb + 403) &&
  rowAt xb (xb + 8) && rowAt xb (xb + 406) &&
  choiceAt (xb + 405) (ninth (xb + 790)) none9 (xb + 799) &&
  choiceAt (xb + 7) (ninth (xb + 799)) (ninth (xb + 392)) (xb + 808)

/-- One copy of the reading of a compressed key. -/
private noncomputable def compressedAt (b : Nat) : Bool :=
  isOp (b - 2) (.binary .add (.node 0) (.const 0xfffffffffffffffd)) &&
  isOp (b - 1) (.binary .less (.node (b - 2)) (.const 1)) &&
  isCall 28 (five 24 ++ [.node (b - 1)]) (span b 12) &&
  isOp (b + 12) (.binary .equal (.node (b + 11)) (.const 0)) &&
  isCall 39 (span b 11) (span (b + 13) 19) &&
  isPick (b + 12) ([.const 0] ++ span b 11 ++ zeros) ([.const 1] ++ span (b + 13) 19)
    (span (b + 32) 20)

/-- The part for a compressed key and the choices by the length and the tag. -/
private noncomputable def restAt : Bool :=
  isCall 52 [.const 0, .const 64] zeros &&
  isOp 18 (.binary .equal (.node 9) (.const 33)) &&
  isOp 19 (.binary .add (.node 0) (.const 0xfffffffffffffffe)) &&
  isOp 20 (.binary .left (.node 19) (.const 32)) &&
  isOp 21 (.binary .rightSigned (.node 20) (.const 32)) &&
  isOp 22 (.binary .and (.node 21) (.const 255)) &&
  isOp 23 (.binary .less (.const 1) (.node 22)) &&
  isCall 7 (nodes [1, 2, 3, 4]) (five 24) &&
  overAt 24 31 86 87 88 && compressedAt 34 && compressedAt 93 &&
  choiceAt 90 (Operand.node 125 :: span 137 8) none9 145 &&
  choiceAt 31 (ninth 145) (Operand.node 66 :: span 78 8) 154 &&
  choiceAt 23 none9 (ninth 154) 163 &&
  isOp 172 (.binary .equal (.node 9) (.const 65)) &&
  isOp 173 (.binary .equal (.node 0) (.const 4)) &&
  isOp 991 (.binary .add (.node 0) (.const 0xfffffffffffffffa)) &&
  isOp 992 (.binary .left (.node 991) (.const 32)) &&
  isOp 993 (.binary .rightSigned (.node 992) (.const 32)) &&
  isOp 994 (.binary .and (.node 993) (.const 255)) &&
  isOp 995 (.binary .less (.const 1) (.node 994)) &&
  choiceAt 995 none9 (ninth 1804) 1813 &&
  choiceAt 173 (ninth 982) (ninth 1813) 1822 &&
  choiceAt 172 (ninth 1822) none9 1831 &&
  choiceAt 18 (ninth 163) (ninth 1831) 1840

set_option maxHeartbeats 2000000 in
-- The check looks up some hundred operations in a list of 1848.
private theorem group4 : groupAt 174 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
-- The check looks up some hundred operations in a list of 1848.
private theorem group67 : groupAt 996 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
-- The check looks up some hundred operations in a list of 1848.
private theorem rest : restAt = true := by decide +kernel

variable {F : Calls} {args : List Word} {w : Nat → Word}

/-- The words of a run of the function. -/
private abbrev Ran (F : Calls) (args : List Word) (w : Nat → Word) : Prop :=
  Trace F ecPubkeyParse.extract 1848 args w

private theorem step (trace : Ran F args w) {i : Nat} {op : Operation} (h : isOp i op = true) :
    w i = op.of F w := by
  simp only [isOp, Bool.and_eq_true, decide_eq_true_eq] at h
  exact trace.step h.1 (Nat.le_of_ble_eq_true h.2)

private theorem value (trace : Ran F args w) {i : Nat} {o : Binary} {x y : Operand}
    (h : isOp i (.binary o x y) = true) : w i = Binary.apply o (x.of w) (y.of w) := by
  rw [step trace h]
  rfl

private theorem called (trace : Ran F args w) {f : Nat} {x z : List Operand}
    (h : isCall f x z = true) :
    z.map (·.of w) = (List.range z.length).map (F f (x.map (·.of w))) := by
  rw [List.range_eq_range']
  exact call_words trace h

private theorem picked (trace : Ran F args w) {c : Nat} {x y z : List Operand}
    (h : isPick c x y z = true) :
    z.map (·.of w) = if w c = 0 then y.map (·.of w) else x.map (·.of w) :=
  pick_words trace h

private theorem added (trace : Ran F args w) {i j c : Nat}
    (h : isOp i (.binary .add (.node j) (.const c)) = true) :
    w i = w j + BitVec.ofNat 64 c := by
  rw [value trace h]
  simp only [Binary.apply, Operand.of]

private theorem subtracted (trace : Ran F args w) {i j k : Nat}
    (h : isOp i (.binary .sub (.node j) (.node k)) = true) : w i = w j - w k := by
  rw [value trace h]
  simp only [Binary.apply, Operand.of]

/-- A choice between two reports. -/
private theorem choose_ (trace : Ran F args w) {c s : Nat} {x y : List Operand}
    {p : Prop} [Decidable p] {a b : Option Point} {fx fy : Word} {vx vy : List Word}
    (h : choiceAt c x y s = true) (xs : x.map (·.of w) = fx :: vx)
    (ys : y.map (·.of w) = fy :: vy) (flag : w c = 0 ↔ ¬p)
    (one : p → Reports fx vx a) (two : ¬p → Reports fy vy b) :
    Reports (w s) ((span (s + 1) 8).map (·.of w)) (if p then a else b) := by
  have := picked trace h
  rw [List.map_cons, xs, ys] at this
  change w s :: (span (s + 1) 8).map (·.of w) = _ at this
  by_cases holds : p
  · rw [ite_eq_right (mt flag.mp (not_not_intro holds))] at this
    obtain ⟨first, rest⟩ := List.cons_eq_cons.mp this
    rw [first, rest, ite_eq_left holds]
    exact one holds
  · rw [ite_eq_left (flag.mpr holds)] at this
    obtain ⟨first, rest⟩ := List.cons_eq_cons.mp this
    rw [first, rest, ite_eq_right holds]
    exact two holds

/-- The contracts of the functions that the parser calls. -/
private structure Contracts (F : Calls) : Prop where
  field : FieldCalls F
  fills : Fills (F 52)
  reads : ReadsElement (F 7)
  lifts : LiftsX (F 28)
  writes : WritesStorage (F 39)

/-- The word of a header test is zero exactly for the two tags of the test. -/
private theorem header_test (h d : Word) (s t : Word)
    (window : 1#64 < (((h + d) <<< (32 : Nat)).sshiftRight 32 &&& 255#64) ↔ ¬(h = s ∨ h = t)) :
    Binary.apply .less 1 (Binary.apply .and (Binary.apply .rightSigned
      (Binary.apply .left (Binary.apply .add h d) 32) 32) 255) = 0 ↔ h = s ∨ h = t := by
  rw [less_apply]
  change (if 1#64 < (((h + d) <<< (32 : Nat)).sshiftRight 32 &&& 255#64) then (1 : Word) else 0) =
    0 ↔ _
  by_cases tags : h = s ∨ h = t
  · rw [ite_eq_right (mt window.mp (not_not_intro tags))]
    exact iff_of_true rfl tags
  · rw [ite_eq_left (window.mpr tags)]
    exact iff_of_false (by decide) tags

private theorem hybrid_window (h : Word) (small : h < 256#64) :
    1#64 < (((h + 0xfffffffffffffffa#64) <<< (32 : Nat)).sshiftRight 32 &&& 255#64) ↔
    ¬(h = 6#64 ∨ h = 7#64) := by
  bv_decide

private theorem compressed_window (h : Word) (small : h < 256#64) :
    1#64 < (((h + 0xfffffffffffffffe#64) <<< (32 : Nat)).sshiftRight 32 &&& 255#64) ↔
    ¬(h = 2#64 ∨ h = 3#64) := by
  bv_decide

/-- A word is one exactly if the difference to a tag is below one. -/
private theorem tag_test (h d t : Word) (zero : h + d = 0 ↔ h = t) :
    Binary.apply .less (Binary.apply .add h d) 1 = if h = t then 1 else 0 := by
  rw [less_apply]
  change (if (h + d).toNat < 1 then (1 : Word) else 0) = _
  have : (h + d).toNat < 1 ↔ h = t := by
    rw [Nat.lt_one_iff, ← zero]
    exact BitVec.toNat_inj (y := 0)
  simp only [this]

private theorem low_bit (y : Word) :
    Binary.apply .and y 1 = if y.toNat % 2 = 1 then 1 else 0 := by
  have bit : (y &&& 1#64).toNat = y.toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  change y &&& 1#64 = _
  refine BitVec.eq_of_toNat_eq ?_
  rw [bit]
  split <;> rename_i h
  · exact h
  · change y.toNat % 2 = 0
    omega

private theorem parity_limbs (y0 y1 y2 y3 y4 : Word) :
    element [y0, y1, y2, y3, y4] % 2 = y0.toNat % 2 := by
  simp only [element, limbs]
  omega

private theorem curve_words {y0 y1 y2 y3 y4 m0 m1 m2 m3 m4 : Word}
    (ty : Within [y0, y1, y2, y3, y4] (magnitude 1))
    (tm : Within [m0, m1, m2, m3, m4] (magnitude 1)) :
    Within [m0 + 0x3ffffbfffff0c3 - y0, m1 + 0x3ffffffffffffc - y1,
        m2 + 0x3ffffffffffffc - y2, m3 + 0x3ffffffffffffc - y3,
        m4 + 0x3fffffffffffc - y4] (magnitude 32) ∧
      element [m0 + 0x3ffffbfffff0c3 - y0, m1 + 0x3ffffffffffffc - y1,
        m2 + 0x3ffffffffffffc - y2, m3 + 0x3ffffffffffffc - y3,
        m4 + 0x3fffffffffffc - y4] + element [y0, y1, y2, y3, y4] =
        element [m0, m1, m2, m3, m4] + (4 * fieldPrime + 7) := by
  simp only [Within, magnitude, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at ty tm
  obtain ⟨a0, a1, a2, a3, a4⟩ := ty
  obtain ⟨b0, b1, b2, b3, b4⟩ := tm
  have part {m y c : Word} (hm : m.toNat < 2 ^ 60) (hc : c.toNat < 2 ^ 60)
      (le : y.toNat ≤ c.toNat) : (m + c - y).toNat = m.toNat + c.toNat - y.toNat := by
    have sum : (m + c).toNat = m.toNat + c.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), sum]
  have c0 : (0x3ffffbfffff0c3 : Word).toNat = 0x3ffffbfffff0c3 := rfl
  have c1 : (0x3ffffffffffffc : Word).toNat = 0x3ffffffffffffc := rfl
  have c4 : (0x3fffffffffffc : Word).toNat = 0x3fffffffffffc := rfl
  have s0 := part (m := m0) (y := y0) (c := 0x3ffffbfffff0c3) (by omega) (by decide) (by omega)
  have s1 := part (m := m1) (y := y1) (c := 0x3ffffffffffffc) (by omega) (by decide) (by omega)
  have s2 := part (m := m2) (y := y2) (c := 0x3ffffffffffffc) (by omega) (by decide) (by omega)
  have s3 := part (m := m3) (y := y3) (c := 0x3ffffffffffffc) (by omega) (by decide) (by omega)
  have s4 := part (m := m4) (y := y4) (c := 0x3fffffffffffc) (by omega) (by decide) (by omega)
  rw [c0] at s0
  rw [c1] at s1 s2 s3
  rw [c4] at s4
  refine ⟨?_, ?_⟩
  · simp only [Within, magnitude, List.forall₂_cons, List.Forall₂.nil, and_true]
    omega
  · simp only [element, limbs, s0, s1, s2, s3, s4, fieldPrime]
    omega

/-- The zero test of the difference decides the curve equation. -/
private theorem curve_zero {s y2 m xv yv xx : Nat} (sum : s + y2 = m + (4 * fieldPrime + 7))
    (square : y2 ≡ yv * yv [MOD fieldPrime]) (first : xx ≡ xv * xv [MOD fieldPrime])
    (cube : m ≡ xx * xv [MOD fieldPrime]) :
    s % fieldPrime = 0 ↔ yv * yv % fieldPrime = (xv * xv * xv + curveB) % fieldPrime := by
  have cast {a b : Nat} (h : a ≡ b [MOD fieldPrime]) : (a : Fp) = b :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have all := congrArg (fun n : Nat => (n : Fp)) sum
  push_cast at all
  rw [cast square, cast cube] at all
  push_cast at all
  rw [cast first] at all
  push_cast at all
  have zero : (fieldPrime : Fp) = 0 := ZMod.natCast_self _
  rw [zero] at all
  have left : s % fieldPrime = 0 ↔ (s : Fp) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact (Nat.dvd_iff_mod_eq_zero ..).symm
  rw [left, ← ZMod.natCast_eq_natCast_iff']
  simp only [curveB, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · intro h
    rw [h, zero_add] at all
    rw [all]
    ring
  · intro h
    rw [h] at all
    linear_combination all

private theorem five_map (xs : Nat) : (five xs).map (·.of w) =
    [w xs, w (xs + 1), w (xs + 2), w (xs + 3), w (xs + 4)] := rfl

/-- The words of one copy of the curve test. -/
private theorem unit_ (trace : Ran F args w) (c : Contracts F) {b xb yb : Nat}
    (h : unitAt b xb yb = true) (tx : Within ((five xb).map (·.of w)) tight)
    (ty : Within ((five yb).map (·.of w)) tight) :
    (span (b + 46) 20).map (·.of w) =
      if element ((five yb).map (·.of w)) * element ((five yb).map (·.of w)) % fieldPrime =
          (element ((five xb).map (·.of w)) * element ((five xb).map (·.of w)) *
            element ((five xb).map (·.of w)) + curveB) % fieldPrime then
        1 :: Secp.row (F 39) 19 ((point xb yb).map (·.of w))
      else 0 :: (point xb yb).map (·.of w) ++ zeros.map (·.of w) := by
  simp only [unitAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sqy, sqx⟩, mul⟩, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, s0⟩, s1⟩, s2⟩, s3⟩, s4⟩,
    test⟩, flag⟩, save⟩, pick⟩ := h
  have small : Within ((five xb).map (·.of w)) (magnitude 8) :=
    within_le tx (by simp [tight, magnitude])
  have small' : Within ((five yb).map (·.of w)) (magnitude 8) :=
    within_le ty (by simp [tight, magnitude])
  -- the two squares and the cube
  have row5 {f : Nat} {x : List Operand} {n : Nat} (h : isCall f x (five n) = true) :
      (five n).map (·.of w) = Secp.row (F f) 5 (x.map (·.of w)) := by
    rw [called trace h, Secp.row]
    rfl
  obtain ⟨by2, ey2⟩ := c.field.sqr _ small'
  obtain ⟨bx2, ex2⟩ := c.field.sqr _ small
  rw [← row5 sqy] at by2 ey2
  rw [← row5 sqx] at bx2 ex2
  obtain ⟨bx3, ex3⟩ := c.field.mul _ _ (within_le bx2 (by simp [magnitude])) small
  have cube : (five (b + 10)).map (·.of w) =
      Secp.row (F 0) 5 ((five (b + 5)).map (·.of w) ++ (five xb).map (·.of w)) := by
    rw [row5 mul, List.map_append]
  rw [← cube] at bx3 ex3
  rw [five_map b] at ey2
  rw [five_map (b + 10)] at bx3 ex3
  -- the difference
  have diff : (five (b + 20)).map (·.of w) =
      [w (b + 10) + 0x3ffffbfffff0c3 - w b, w (b + 11) + 0x3ffffffffffffc - w (b + 1),
        w (b + 12) + 0x3ffffffffffffc - w (b + 2), w (b + 13) + 0x3ffffffffffffc - w (b + 3),
        w (b + 14) + 0x3fffffffffffc - w (b + 4)] := by
    have v0 : w (b + 15) = w (b + 10) + 0x3ffffbfffff0c3 := added trace a0
    have v1 : w (b + 16) = w (b + 11) + 0x3ffffffffffffc := added trace a1
    have v2 : w (b + 17) = w (b + 12) + 0x3ffffffffffffc := added trace a2
    have v3 : w (b + 18) = w (b + 13) + 0x3ffffffffffffc := added trace a3
    have v4 : w (b + 19) = w (b + 14) + 0x3fffffffffffc := added trace a4
    have u0 : w (b + 20) = w (b + 15) - w b := subtracted trace s0
    have u1 : w (b + 21) = w (b + 16) - w (b + 1) := subtracted trace s1
    have u2 : w (b + 22) = w (b + 17) - w (b + 2) := subtracted trace s2
    have u3 : w (b + 23) = w (b + 18) - w (b + 3) := subtracted trace s3
    have u4 : w (b + 24) = w (b + 19) - w (b + 4) := subtracted trace s4
    change [w (b + 20), w (b + 21), w (b + 22), w (b + 23), w (b + 24)] = _
    rw [u0, u1, u2, u3, u4, v0, v1, v2, v3, v4]
  obtain ⟨bounded, sum⟩ := curve_words (y0 := w b) (y1 := w (b + 1)) (y2 := w (b + 2))
    (y3 := w (b + 3)) (y4 := w (b + 4)) (m0 := w (b + 10)) (m1 := w (b + 11))
    (m2 := w (b + 12)) (m3 := w (b + 13)) (m4 := w (b + 14)) by2 bx3
  have zt := c.field.zero _ bounded
  rw [← diff] at zt
  have tested : w (b + 25) = F 5 ((five (b + 20)).map (·.of w)) 0 := by
    have := called trace test
    exact List.head_eq_of_cons_eq this
  rw [← tested] at zt
  have failed : w (b + 26) = if w (b + 25) = 0 then 1 else 0 :=
    (value trace flag).trans (equal_apply _ _)
  -- the two results
  have saved : (span (b + 27) 19).map (·.of w) =
      Secp.row (F 39) 19 ((point xb yb).map (·.of w)) := by
    rw [called trace save, Secp.row]
    rfl
  have out := picked trace pick
  rw [List.map_append, List.map_append, List.map_append, saved] at out
  rw [← diff] at sum
  generalize element ((five (b + 20)).map (·.of w)) = sv at sum zt
  generalize element [w b, w (b + 1), w (b + 2), w (b + 3), w (b + 4)] = y2 at sum ey2
  generalize element [w (b + 10), w (b + 11), w (b + 12), w (b + 13), w (b + 14)] = m at sum ex3
  generalize element ((five (b + 5)).map (·.of w)) = xx at ex2 ex3
  generalize element ((five xb).map (·.of w)) = xv at ex2 ex3 ⊢
  generalize element ((five yb).map (·.of w)) = yv at ey2 ⊢
  have decides := curve_zero sum ey2 ex2 ex3
  rw [out]
  by_cases on : yv * yv % fieldPrime = (xv * xv * xv + curveB) % fieldPrime
  · rw [ite_eq_left on]
    have one : w (b + 25) = 1 := zt.trans (ite_eq_left (decides.mpr on))
    have off : w (b + 26) = 0 := by rw [failed, one]; rfl
    rw [ite_eq_left off]
    rfl
  · rw [ite_eq_right on]
    have none' : w (b + 25) = 0 := zt.trans (ite_eq_right (mt decides.mp on))
    have set : w (b + 26) ≠ 0 := by rw [failed, none']; decide
    rw [ite_eq_right set]
    rfl

/-- The curve equation and the parity rule of the hybrid tags. -/
private def Good (tag : Word) (x y : Nat) : Prop :=
  y * y % fieldPrime = (x * x * x + curveB) % fieldPrime ∧
    (tag = 6 ∨ tag = 7 → (tag = 7 ↔ y % 2 = 1))

private instance (tag : Word) (x y : Nat) : Decidable (Good tag x y) := by
  unfold Good; infer_instance

/-- The five operations of a header test. -/
private theorem header_ (trace : Ran F args w) {i j k l m d : Nat}
    (h1 : isOp i (.binary .add (.node 0) (.const d)) = true)
    (h2 : isOp j (.binary .left (.node i) (.const 32)) = true)
    (h3 : isOp k (.binary .rightSigned (.node j) (.const 32)) = true)
    (h4 : isOp l (.binary .and (.node k) (.const 255)) = true)
    (h5 : isOp m (.binary .less (.const 1) (.node l)) = true) :
    w m = Binary.apply .less 1 (Binary.apply .and (Binary.apply .rightSigned
      (Binary.apply .left (Binary.apply .add (w 0) (BitVec.ofNat 64 d)) 32) 32) 255) := by
  rw [value trace h5]
  simp only [Operand.of]
  rw [value trace h4]
  simp only [Operand.of]
  rw [value trace h3]
  simp only [Operand.of]
  rw [value trace h2]
  simp only [Operand.of]
  rw [value trace h1]
  rfl

/-- The word of an equality test with a constant is zero exactly if the values differ. -/
private theorem differs (trace : Ran F args w) {i j k : Nat}
    (h : isOp i (.binary .equal (.node j) (.const k)) = true) :
    w i = 0 ↔ ¬w j = BitVec.ofNat 64 k := by
  rw [value trace h]
  change Binary.apply .equal (w j) (BitVec.ofNat 64 k) = 0 ↔ _
  rw [equal_apply]
  split <;> rename_i same
  · exact iff_of_false (by decide) (not_not_intro same)
  · exact iff_of_true rfl same

/-- One copy of the check of an uncompressed key. -/
private theorem quarter_ (trace : Ran F args w) (c : Contracts F) {q xb yb : Nat}
    (h : quarterAt q xb yb = true) (byte : (w 0).toNat < 256)
    (tx : Within ((five xb).map (·.of w)) tight) (ty : Within ((five yb).map (·.of w)) tight) :
    (span (q + 156) 20).map (·.of w) =
      if Good (w 0) (element ((five xb).map (·.of w))) (element ((five yb).map (·.of w))) then
        1 :: Secp.row (F 39) 19 ((point xb yb).map (·.of w))
      else 0 :: (point xb yb).map (·.of w) ++ zeros.map (·.of w) := by
  simp only [quarterAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, first⟩, p1⟩, p2⟩, p3⟩, p4⟩, second⟩, pick⟩, last⟩ := h
  have one := unit_ trace c first tx ty
  have two := unit_ trace c second tx ty
  rw [show q + 70 + 46 = q + 116 by omega] at two
  have header : w (q - 1) = 0 ↔ w 0 = 6 ∨ w 0 = 7 := by
    rw [header_ trace h1 h2 h3 h4 h5]
    exact header_test _ _ _ _ (hybrid_window _ byte)
  have parity : w (q + 69) = 0 ↔
      ¬(w 0 = 7 ↔ element ((five yb).map (·.of w)) % 2 = 1) := by
    have seven : w (q + 67) = if w 0 = 7 then 1 else 0 := by
      rw [value trace p2]
      simp only [Operand.of]
      rw [value trace p1]
      simp only [Operand.of]
      refine tag_test _ _ _ ?_
      change w 0 + 0xfffffffffffffff9#64 = 0 ↔ w 0 = 7#64
      generalize w 0 = t
      bv_decide
    have odd : w (q + 68) = if (w yb).toNat % 2 = 1 then 1 else 0 := by
      rw [value trace p3]
      exact low_bit _
    have limb : element ((five yb).map (·.of w)) % 2 = (w yb).toNat % 2 := by
      rw [five_map]
      exact parity_limbs ..
    rw [value trace p4]
    change Binary.apply .equal (w (q + 67)) (w (q + 68)) = 0 ↔ _
    rw [equal_apply, seven, odd, limb]
    by_cases a : w 0 = 7 <;> by_cases b : (w yb).toNat % 2 = 1 <;> simp [a, b]
  rw [picked trace last, picked trace pick, one, two]
  unfold Good
  generalize element ((five xb).map (·.of w)) = xv
  generalize element ((five yb).map (·.of w)) = yv at parity ⊢
  by_cases on : yv * yv % fieldPrime = (xv * xv * xv + curveB) % fieldPrime
  · simp only [on, true_and, ite_true]
    by_cases hybrid : w 0 = 6 ∨ w 0 = 7
    · rw [ite_eq_left (header.mpr hybrid)]
      by_cases same : w 0 = 7 ↔ yv % 2 = 1
      · rw [ite_eq_right (mt parity.mp (not_not_intro same)), ite_eq_left fun _ => same]
      · rw [ite_eq_left (parity.mpr same), ite_eq_right fun h => same (h hybrid)]
        rfl
    · rw [ite_eq_right (mt header.mp hybrid), ite_eq_left fun h => absurd h hybrid]
  · simp only [on, false_and, ite_false]
    split <;> [split; skip] <;> rfl

/-- The result of one copy. -/
private theorem copied (trace : Ran F args w) (c : Contracts F) {q xb yb : Nat}
    (h : quarterAt q xb yb = true) (byte : (w 0).toNat < 256)
    (zeroed : zeros.map (·.of w) = List.replicate 8 0)
    (tx : Within ((five xb).map (·.of w)) tight) (ty : Within ((five yb).map (·.of w)) tight)
    (xs : element ((five xb).map (·.of w)) < fieldPrime)
    (ys : element ((five yb).map (·.of w)) < fieldPrime) :
    Reports (w (q + 156)) ((span (q + 168) 8).map (·.of w))
      (if Good (w 0) (element ((five xb).map (·.of w))) (element ((five yb).map (·.of w))) then
        some (.affine (element ((five xb).map (·.of w))) (element ((five yb).map (·.of w))))
      else none) := by
  have out := quarter_ trace c h byte tx ty
  have flag : w (q + 156) = ((span (q + 156) 20).map (·.of w)).headD 0 := rfl
  have stored : (span (q + 168) 8).map (·.of w) =
      ((span (q + 156) 20).map (·.of w)).drop 12 := rfl
  rw [flag, stored, out]
  have whole : (point xb yb).map (·.of w) =
      (five xb).map (·.of w) ++ (five yb).map (·.of w) ++ [0] := by
    rw [point, List.map_append, List.map_append]
    rfl
  have loose : Within ((point xb yb).map (·.of w))
      (magnitude 32 ++ magnitude 32 ++ [2 ^ 64 - 1]) := by
    rw [whole]
    exact Within.append (Within.append (within_le tx (by simp [tight, magnitude]))
      (within_le ty (by simp [tight, magnitude]))) (.cons (by decide) .nil)
  split
  · obtain ⟨-, first, second⟩ := c.writes _ loose
    have five_ (n : Nat) : ((five n).map (·.of w)).length = 5 := rfl
    have x5 : ((point xb yb).map (·.of w)).take 5 = (five xb).map (·.of w) := by
      rw [whole, List.append_assoc, List.take_left' (five_ xb)]
    have y5 : (((point xb yb).map (·.of w)).drop 5).take 5 = (five yb).map (·.of w) := by
      rw [whole, List.append_assoc, List.drop_left' (five_ xb), List.take_left' (five_ yb)]
    rw [x5, Nat.mod_eq_of_lt xs] at first
    rw [y5, Nat.mod_eq_of_lt ys] at second
    refine ⟨rfl, first, ?_⟩
    change limbs 64 (((Secp.row (F 39) 19 ((point xb yb).map (·.of w))).drop 11).drop 4) = _
    rw [List.drop_drop]
    exact second
  · exact ⟨rfl, zeroed⟩

/-- The range test of five limbs. -/
private theorem over_ (trace : Ran F args w) {yb m a l0 l1 : Nat}
    (h : overAt yb m a l0 l1 = true) (ty : Within ((five yb).map (·.of w)) tight) :
    fieldPrime ≤ element ((five yb).map (·.of w)) ↔ w m ≠ 0 ∧ w (a + 4) = 0 := by
  simp only [overAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have mid : w m = if 0xfffffffffffff = w (yb + 3) &&& w (yb + 2) &&& w (yb + 1) then 1 else 0 := by
    have one : w (m - 2) = w (yb + 3) &&& w (yb + 2) := value trace h1
    have two : w (m - 1) = w (m - 2) &&& w (yb + 1) := value trace h2
    rw [value trace h3, ← one, ← two]
    exact equal_apply _ _
  have s1 : w a = w (yb + 4) + 0xffff000000000001#64 := added trace h4
  have s2 : w l0 = if (w a).toNat < 1 then 1 else 0 := (value trace h5).trans (less_apply _ _)
  have s3 : w l1 = if 0xffffefffffc2e < (w yb).toNat then 1 else 0 :=
    (value trace h6).trans (less_apply _ _)
  have s4 : w (a + 3) = w l0 &&& w l1 := value trace h7
  have s5 : w (a + 4) = if w (a + 3) = 0 then 1 else 0 := (value trace h8).trans (equal_apply _ _)
  have low : w m ≠ 0 ↔ w (yb + 3) &&& w (yb + 2) &&& w (yb + 1) = 0xfffffffffffff := by
    rw [mid]
    by_cases h : (0xfffffffffffff : Word) = w (yb + 3) &&& w (yb + 2) &&& w (yb + 1)
    · rw [ite_eq_left h]
      exact iff_of_true (by decide) h.symm
    · rw [ite_eq_right h]
      exact iff_of_false (by decide) fun eq => h eq.symm
  have high : w (a + 4) = 0 ↔ w (yb + 4) = 0xffffffffffff ∧ 0xffffefffffc2e < (w yb).toNat := by
    have small : (w a).toNat < 1 ↔ w (yb + 4) = 0xffffffffffff := by
      rw [s1, Nat.lt_one_iff, ← top_saturated]
      exact BitVec.toNat_inj (y := 0)
    rw [← small, s5, s4, s2, s3]
    by_cases one : (w a).toNat < 1 <;> by_cases two : 0xffffefffffc2e < (w yb).toNat <;>
      simp [one, two]
  rw [low, high, five_map]
  rw [five_map] at ty
  exact element_large ty

/-- The two copies for the two ways of a range test. -/
private theorem row_ (trace : Ran F args w) (c : Contracts F) {xb yb : Nat}
    (h : rowAt xb yb = true) (byte : (w 0).toNat < 256)
    (zeroed : zeros.map (·.of w) = List.replicate 8 0) {y : List Word} (four : y.length = 4)
    (input : (nodes [5, 6, 7, 8]).map (·.of w) = y)
    (tx : Within ((five xb).map (·.of w)) tight)
    (xs : element ((five xb).map (·.of w)) < fieldPrime) :
    Reports (w (yb + 384)) ((span (yb + 385) 8).map (·.of w))
      (if bigEndian y < fieldPrime ∧
          Good (w 0) (element ((five xb).map (·.of w))) (bigEndian y) then
        some (.affine (element ((five xb).map (·.of w))) (bigEndian y))
      else none) := by
  simp only [rowAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨read, over⟩, first⟩, second⟩, inner⟩, outer⟩ := h
  have readIn : (five yb).map (·.of w) = Secp.row (F 7) 5 y := by
    rw [called trace read, input, Secp.row]
    rfl
  obtain ⟨ty, value_⟩ := c.reads y four
  rw [← readIn] at ty value_
  have range := over_ trace over ty
  rw [show yb + 189 + 4 = yb + 193 by omega, value_] at range
  have one (small : bigEndian y < fieldPrime) :=
    copied trace c first byte zeroed tx ty xs (value_ ▸ small)
  have two (small : bigEndian y < fieldPrime) :=
    copied trace c second byte zeroed tx ty xs (value_ ▸ small)
  simp only [value_] at one two
  generalize element ((five xb).map (·.of w)) = xv at one two ⊢
  generalize bigEndian y = yv at range one two ⊢
  have small_of (other : w (yb + 193) ≠ 0) : yv < fieldPrime :=
    Nat.lt_of_not_le fun big => other (range.mp big).2
  have low_of (zero : w (yb + 7) = 0) : yv < fieldPrime :=
    Nat.lt_of_not_le fun big => (range.mp big).1 zero
  have none_ (R : Option Point) : none9.map (·.of w) = 0 :: List.replicate 8 0 ∧
      Reports 0 (List.replicate 8 0) none := ⟨by rw [none9, List.map_cons, zeroed]; rfl, rfl, rfl⟩
  have upper := choose_ (p := w (yb + 193) ≠ 0) trace inner (x := quarterResult (yb + 199))
    (y := none9) (a := if Good (w 0) xv yv then
      some (.affine xv yv) else none) (b := none)
    rfl (none_ none).1 (by simp) (fun other => two (small_of other)) fun _ => (none_ none).2
  have both := choose_ (p := w (yb + 7) ≠ 0) trace outer (x := ninth (yb + 375))
    (y := quarterResult (yb + 13))
    (a := if w (yb + 193) ≠ 0 then
      (if Good (w 0) xv yv then
        some (.affine xv yv) else none) else none)
    (b := if Good (w 0) xv yv ∧
        yv < fieldPrime then
      some (.affine xv yv) else none)
    rfl rfl (by simp) (fun _ => upper) fun zero => by
      have small := low_of (Classical.not_not.mp zero)
      simp only [small, and_true]
      exact one small
  convert both using 1
  by_cases big : fieldPrime ≤ yv
  · obtain ⟨mid, last⟩ := range.mp big
    rw [ite_eq_right fun h => Nat.not_lt.mpr big h.1, ite_eq_left mid,
      ite_eq_right (not_not_intro last)]
  · have small := Nat.lt_of_not_le big
    simp only [small, true_and, and_true]
    by_cases mid : w (yb + 7) = 0
    · rw [ite_eq_right (not_not_intro mid)]
    · rw [ite_eq_left mid, ite_eq_left fun zero => big (range.mpr ⟨mid, zero⟩)]

/-- The uncompressed key with the limbs of `x` from `xb` on. -/
private theorem group_ (trace : Ran F args w) (c : Contracts F) {xb : Nat}
    (h : groupAt xb = true) (byte : (w 0).toNat < 256)
    (zeroed : zeros.map (·.of w) = List.replicate 8 0) {x y : List Word} (four : x.length = 4)
    (four' : y.length = 4) (inputX : (nodes [1, 2, 3, 4]).map (·.of w) = x)
    (inputY : (nodes [5, 6, 7, 8]).map (·.of w) = y) :
    Reports (w (xb + 808)) ((span (xb + 809) 8).map (·.of w))
      (if bigEndian x < fieldPrime ∧ bigEndian y < fieldPrime ∧
          Good (w 0) (bigEndian x) (bigEndian y) then
        some (.affine (bigEndian x) (bigEndian y))
      else none) := by
  simp only [groupAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨read, over⟩, first⟩, second⟩, inner⟩, outer⟩ := h
  have readIn : (five xb).map (·.of w) = Secp.row (F 7) 5 x := by
    rw [called trace read, inputX, Secp.row]
    rfl
  obtain ⟨tx, value_⟩ := c.reads x four
  rw [← readIn] at tx value_
  have range := over_ trace over tx
  rw [show xb + 401 + 4 = xb + 405 by omega, value_] at range
  have one (small : bigEndian x < fieldPrime) :=
    row_ trace c first byte zeroed four' inputY tx (value_ ▸ small)
  have two (small : bigEndian x < fieldPrime) :=
    row_ trace c second byte zeroed four' inputY tx (value_ ▸ small)
  simp only [value_] at one two
  generalize bigEndian x = xv at range one two ⊢
  generalize bigEndian y = yv at one two ⊢
  rw [show xb + 8 + 384 = xb + 392 by omega, show xb + 8 + 385 = xb + 393 by omega] at one
  rw [show xb + 406 + 384 = xb + 790 by omega, show xb + 406 + 385 = xb + 791 by omega] at two
  have small_of (other : w (xb + 405) ≠ 0) : xv < fieldPrime :=
    Nat.lt_of_not_le fun big => other (range.mp big).2
  have low_of (zero : w (xb + 7) = 0) : xv < fieldPrime :=
    Nat.lt_of_not_le fun big => (range.mp big).1 zero
  have none_ : none9.map (·.of w) = 0 :: List.replicate 8 0 ∧
      Reports 0 (List.replicate 8 0) none := ⟨by rw [none9, List.map_cons, zeroed]; rfl, rfl, rfl⟩
  have upper := choose_ (p := w (xb + 405) ≠ 0) trace inner (x := ninth (xb + 790))
    (y := none9)
    (a := if yv < fieldPrime ∧ Good (w 0) xv yv then some (.affine xv yv) else none) (b := none)
    rfl none_.1 (by simp) (fun other => two (small_of other)) fun _ => none_.2
  have both := choose_ (p := w (xb + 7) ≠ 0) trace outer (x := ninth (xb + 799))
    (y := ninth (xb + 392))
    (a := if w (xb + 405) ≠ 0 then
      (if yv < fieldPrime ∧ Good (w 0) xv yv then some (.affine xv yv) else none) else none)
    (b := if xv < fieldPrime ∧ yv < fieldPrime ∧ Good (w 0) xv yv then
      some (.affine xv yv) else none)
    rfl rfl (by simp) (fun _ => upper) fun zero => by
      have small := low_of (Classical.not_not.mp zero)
      simp only [small, true_and]
      exact one small
  convert both using 1
  by_cases big : fieldPrime ≤ xv
  · obtain ⟨mid, last⟩ := range.mp big
    rw [ite_eq_right fun h => Nat.not_lt.mpr big h.1, ite_eq_left mid,
      ite_eq_right (not_not_intro last)]
  · have small := Nat.lt_of_not_le big
    simp only [small, true_and]
    by_cases mid : w (xb + 7) = 0
    · rw [ite_eq_right (not_not_intro mid)]
    · rw [ite_eq_left mid, ite_eq_left fun zero => big (range.mpr ⟨mid, zero⟩)]

/-- One copy of the reading of a compressed key. -/
private theorem compressed_ (trace : Ran F args w) (c : Contracts F) {b : Nat}
    (h : compressedAt b = true) (zeroed : zeros.map (·.of w) = List.replicate 8 0)
    (tx : Within ((five 24).map (·.of w)) tight)
    (xs : element ((five 24).map (·.of w)) < fieldPrime) :
    Reports (w (b + 32)) ((span (b + 44) 8).map (·.of w))
      (liftXWithParity (element ((five 24).map (·.of w))) (w 0 == 3)) := by
  simp only [compressedAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, lift⟩, flag⟩, save⟩, pick⟩ := h
  have odd : w (b - 1) = if w 0 = 3 then 1 else 0 := by
    rw [value trace h2]
    simp only [Operand.of]
    rw [value trace h1]
    refine tag_test _ _ _ ?_
    change w 0 + 0xfffffffffffffffd#64 = 0 ↔ w 0 = 3#64
    generalize w 0 = t
    bv_decide
  have parity : (w (b - 1) == 1) = (w 0 == 3) := by
    rw [odd]
    by_cases three : w 0 = 3
    · rw [ite_eq_left three, three]
      rfl
    · rw [ite_eq_right three]
      exact (beq_eq_false_iff_ne.mpr three).symm
  have five_ : ((five 24).map (·.of w)).length = 5 := rfl
  have input : (five 24 ++ [Operand.node (b - 1)]).map (·.of w) =
      (five 24).map (·.of w) ++ [w (b - 1)] := by
    rw [List.map_append]
    rfl
  have fit : Within ((five 24).map (·.of w) ++ [w (b - 1)]) (magnitude 1 ++ [1]) := by
    refine Within.append (within_le tx (by simp [tight, magnitude])) (.cons ?_ .nil)
    rw [odd]
    split <;> decide
  have lifted := c.lifts _ fit
  rw [List.take_left' five_] at lifted
  have bit : (((five 24).map (·.of w) ++ [w (b - 1)]).getD 5 0) = w (b - 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), five_]
    rfl
  rw [bit, parity, Nat.mod_eq_of_lt xs] at lifted
  have out := called trace lift
  rw [input] at out
  generalize (five 24).map (·.of w) ++ [w (b - 1)] = a at out lifted
  have ge : (span b 11).map (·.of w) = Secp.row (F 28) 11 a := by
    have := congrArg (List.take 11) out
    rw [← List.map_take, ← List.map_take] at this
    exact this
  have answer : w (b + 11) = F 28 a 11 := by
    have := congrArg (List.drop 11) out
    rw [← List.map_drop, ← List.map_drop] at this
    exact List.head_eq_of_cons_eq this
  have saved : (span (b + 13) 19).map (·.of w) =
      Secp.row (F 39) 19 ((span b 11).map (·.of w)) := by
    rw [called trace save, Secp.row]
    rfl
  have failed : w (b + 12) = if F 28 a 11 = 0 then 1 else 0 := by
    rw [← answer]
    exact (value trace flag).trans (equal_apply _ _)
  have both := picked trace pick
  rw [List.map_append, List.map_append, List.map_append, saved, ge] at both
  have flag_ : w (b + 32) = ((span (b + 32) 20).map (·.of w)).headD 0 := rfl
  have stored : (span (b + 44) 8).map (·.of w) =
      ((span (b + 32) 20).map (·.of w)).drop 12 := rfl
  rw [flag_, stored, both]
  generalize element ((five 24).map (·.of w)) = xv at lifted xs ⊢
  rcases h : liftXWithParity xv (w 0 == 3) with _ | P
  · rw [h] at lifted
    have set : w (b + 12) ≠ 0 := by rw [failed, ite_eq_left lifted]; decide
    rw [ite_eq_right set]
    exact ⟨rfl, zeroed⟩
  · rw [h] at lifted
    obtain ⟨found, point'⟩ := lifted
    have off : w (b + 12) = 0 := by rw [failed, found]; rfl
    rw [ite_eq_left off]
    obtain ⟨y, rfl, curved⟩ := liftXWithParity_affine h
    rw [Point.toMathlib_affine curved] at point'
    obtain ⟨bounded, coordinates⟩ := point'
    have finite : (Secp.row (F 28) 11 a).getD 10 0 = 0 := by
      by_contra other
      rw [ite_eq_right other] at coordinates
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ coordinates
    rw [ite_eq_left finite] at coordinates
    obtain ⟨_, same⟩ := coordinates
    injection same with first_ second_
    have loose : Within (Secp.row (F 28) 11 a)
        (magnitude 32 ++ magnitude 32 ++ [2 ^ 64 - 1]) :=
      within_le bounded (by simp [geBounds, magnitude])
    obtain ⟨-, left, right⟩ := c.writes _ loose
    have residue {n m : Nat} (lt : m < fieldPrime) (h : (m : Fp) = (n : Fp)) :
        n % fieldPrime = m :=
      ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h).symm.trans (Nat.mod_eq_of_lt lt)
    refine ⟨rfl, ?_, ?_⟩
    · exact left.trans (residue xs first_)
    · change limbs 64 (((Secp.row (F 39) 19 (Secp.row (F 28) 11 a)).drop 11).drop 4) = y
      rw [List.drop_drop]
      exact right.trans (residue ((Point.onCurve_affine_iff _ _).mp curved).2.1 second_)

/-- The function parses a public key. -/
theorem ecPubkeyParse_parses {F : Calls} (field : FieldCalls F) (fills : Fills (F 52))
    (reads : ReadsElement (F 7)) (lifts : LiftsX (F 28)) (writes : WritesStorage (F 39)) :
    ParsesPublicKey (ecPubkeyParse.extract.eval F) := by
  intro tag len x y four four' byte
  have c : Contracts F := ⟨field, fills, reads, lifts, writes⟩
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ a b c d, x = [a, b, c, d] := by
    match x, four with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨y0, y1, y2, y3, rfl⟩ : ∃ a b c d, y = [a, b, c, d] := by
    match y, four' with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have numbers : ecPubkeyParse.extract.numbered 10 1848 = true := by decide +kernel
  have outs : ecPubkeyParse.extract.outs = span 1841 8 ++ [.node 1840] := by decide +kernel
  -- the argument words and the results
  obtain ⟨w, trace⟩ : ∃ w : Nat → Word,
      Ran F (tag :: ([x0, x1, x2, x3] ++ [y0, y1, y2, y3] ++ [len])) w :=
    ⟨_, Extract.trace (F := F) (e := ecPubkeyParse.extract) (last := 1848) numbers⟩
  have result := trace.result
  rw [Extract.result, outs] at result
  have word (i : Nat) (lt : i < 10) :
      w i = (tag :: ([x0, x1, x2, x3] ++ [y0, y1, y2, y3] ++ [len])).getD i 0 := trace.arg i lt
  have tag_ : w 0 = tag := word 0 (by omega)
  have len_ : w 9 = len := word 9 (by omega)
  have inputX : (nodes [1, 2, 3, 4]).map (·.of w) = [x0, x1, x2, x3] := by
    change [w 1, w 2, w 3, w 4] = _
    rw [word 1 (by omega), word 2 (by omega), word 3 (by omega), word 4 (by omega)]
    rfl
  have inputY : (nodes [5, 6, 7, 8]).map (·.of w) = [y0, y1, y2, y3] := by
    change [w 5, w 6, w 7, w 8] = _
    rw [word 5 (by omega), word 6 (by omega), word 7 (by omega), word 8 (by omega)]
    rfl
  have results : Secp.row (ecPubkeyParse.extract.eval F) 8
        (tag :: ([x0, x1, x2, x3] ++ [y0, y1, y2, y3] ++ [len])) =
        (span 1841 8).map (·.of w) ∧
      ecPubkeyParse.extract.eval F (tag :: ([x0, x1, x2, x3] ++ [y0, y1, y2, y3] ++ [len])) 8 =
        w 1840 := ⟨congrArg (List.take 8) result, congrArg (·.getD 8 0) result⟩
  rw [results.1, results.2]
  have byte' : (w 0).toNat < 256 := tag_ ▸ byte
  have checks := rest
  simp only [restAt, Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fill, is33⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, read⟩, over⟩,
    first⟩, second⟩,
    c90⟩, c31⟩, c23⟩, is65⟩, is4⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, c995⟩, c173⟩, c172⟩, c18⟩ := checks
  have zeroed : zeros.map (·.of w) = List.replicate 8 0 := by
    rw [called trace fill]
    change (List.range 8).map (F 52 [0, 64]) = _
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil, fills 0 (by decide), fills 1 (by decide),
      fills 2 (by decide), fills 3 (by decide), fills 4 (by decide), fills 5 (by decide),
      fills 6 (by decide), fills 7 (by decide)]
    rfl
  have none_ : none9.map (·.of w) = 0 :: List.replicate 8 0 ∧
      Reports 0 (List.replicate 8 0) none := ⟨by rw [none9, List.map_cons, zeroed]; rfl, rfl, rfl⟩
  -- the key with 33 bytes
  have readIn : (five 24).map (·.of w) = Secp.row (F 7) 5 [x0, x1, x2, x3] := by
    rw [called trace read, inputX, Secp.row]
    rfl
  obtain ⟨tx, value_⟩ := c.reads [x0, x1, x2, x3] rfl
  rw [← readIn] at tx value_
  have range := over_ trace over tx
  rw [show 86 + 4 = 90 by omega, value_] at range
  have low (small : bigEndian [x0, x1, x2, x3] < fieldPrime) :
      Reports (w 66) ((span 78 8).map (·.of w))
        (liftXWithParity (bigEndian [x0, x1, x2, x3]) (w 0 == 3)) ∧
      Reports (w 125) ((span 137 8).map (·.of w))
        (liftXWithParity (bigEndian [x0, x1, x2, x3]) (w 0 == 3)) := by
    have one := compressed_ trace c first zeroed tx (value_ ▸ small)
    have two := compressed_ trace c second zeroed tx (value_ ▸ small)
    rw [value_] at one two
    exact ⟨one, two⟩
  have large (big : fieldPrime ≤ bigEndian [x0, x1, x2, x3]) :
      liftXWithParity (bigEndian [x0, x1, x2, x3]) (w 0 == 3) = none := by
    rw [liftXWithParity, ite_eq_right (Nat.not_lt.mpr big)]
  have header : w 23 = 0 ↔ w 0 = 2 ∨ w 0 = 3 := by
    rw [header_ trace a1 a2 a3 a4 a5]
    exact header_test _ _ _ _ (compressed_window _ byte')
  have compressed : Reports (w 163) ((span 164 8).map (·.of w))
      (if ¬(w 0 = 2 ∨ w 0 = 3) then none
        else liftXWithParity (bigEndian [x0, x1, x2, x3]) (w 0 == 3)) := by
    generalize bigEndian [x0, x1, x2, x3] = xv at range low large ⊢
    generalize liftXWithParity xv (w 0 == 3) = key at low large ⊢
    have small_of (other : w 90 ≠ 0) : xv < fieldPrime :=
      Nat.lt_of_not_le fun big => other (range.mp big).2
    have low_of (zero : w 31 = 0) : xv < fieldPrime :=
      Nat.lt_of_not_le fun big => (range.mp big).1 zero
    have upper := choose_ (p := w 90 ≠ 0) trace c90 (x := Operand.node 125 :: span 137 8)
      (y := none9) (a := key) (b := none) rfl none_.1 (by simp)
      (fun other => (low (small_of other)).2) fun _ => none_.2
    have both := choose_ (p := w 31 ≠ 0) trace c31 (x := ninth 145)
      (y := Operand.node 66 :: span 78 8) (a := if w 90 ≠ 0 then key else none) (b := key)
      rfl rfl (by simp) (fun _ => upper) fun zero =>
        (low (low_of (Classical.not_not.mp zero))).1
    have same : (if w 31 ≠ 0 then (if w 90 ≠ 0 then key else none) else key) = key := by
      by_cases big : fieldPrime ≤ xv
      · obtain ⟨mid, last⟩ := range.mp big
        rw [ite_eq_left mid, ite_eq_right (not_not_intro last), large big]
      · by_cases mid : w 31 = 0
        · rw [ite_eq_right (not_not_intro mid)]
        · rw [ite_eq_left mid, ite_eq_left fun zero => big (range.mpr ⟨mid, zero⟩)]
    rw [same] at both
    exact choose_ (p := ¬(w 0 = 2 ∨ w 0 = 3)) trace c23 (x := none9) (y := ninth 154)
      none_.1 rfl (header.trans Classical.not_not.symm) (fun _ => none_.2) fun _ => both
  -- the key with 65 bytes
  have plain := group_ trace c group4 byte' zeroed (x := [x0, x1, x2, x3])
    (y := [y0, y1, y2, y3]) rfl rfl inputX inputY
  have hybrid := group_ trace c group67 byte' zeroed (x := [x0, x1, x2, x3])
    (y := [y0, y1, y2, y3]) rfl rfl inputX inputY
  rw [show 174 + 808 = 982 by omega, show 174 + 809 = 983 by omega] at plain
  rw [show 996 + 808 = 1804 by omega, show 996 + 809 = 1805 by omega] at hybrid
  have header' : w 995 = 0 ↔ w 0 = 6 ∨ w 0 = 7 := by
    rw [header_ trace b1 b2 b3 b4 b5]
    exact header_test _ _ _ _ (hybrid_window _ byte')
  have two := choose_ (p := ¬(w 0 = 6 ∨ w 0 = 7)) trace c995 (x := none9) (y := ninth 1804)
    none_.1 rfl (header'.trans Classical.not_not.symm) (fun _ => none_.2) fun _ => hybrid
  have three := choose_ (p := w 0 = 4) trace c173 (x := ninth 982) (y := ninth 1813)
    rfl rfl (differs trace is4) (fun _ => plain) fun _ => two
  have long := choose_ (p := w 9 = 65) trace c172 (x := ninth 1822) (y := none9)
    rfl none_.1 (differs trace is65) (fun _ => three) fun _ => none_.2
  have all := choose_ (p := w 9 = 33) trace c18 (x := ninth 163) (y := ninth 1831)
    rfl rfl (differs trace is33) (fun _ => compressed) fun _ => long
  rw [show 1840 + 1 = 1841 by omega] at all
  convert all using 1
  rw [publicKey, tag_, len_]
  by_cases short : len = 33
  · rw [ite_eq_left short, ite_eq_left short]
    by_cases tags : tag = 2 ∨ tag = 3
    · rw [ite_eq_left tags, ite_eq_right (not_not_intro tags)]
    · rw [ite_eq_right tags, ite_eq_left tags]
  rw [ite_eq_right short, ite_eq_right short]
  by_cases full : len = 65
  swap
  · rw [ite_eq_right full, ite_eq_right full]
  rw [ite_eq_left full, ite_eq_left full]
  unfold Good
  simp only [Point.OnCurve]
  generalize bigEndian [x0, x1, x2, x3] = xv
  generalize bigEndian [y0, y1, y2, y3] = yv
  by_cases four_ : tag = 4
  · subst four_
    have no : ¬((4 : Word) = 6 ∨ (4 : Word) = 7) := by decide
    simp only [no, false_implies, and_true, true_or, true_and, ite_true]
  rw [ite_eq_right four_]
  by_cases mixed : tag = 6 ∨ tag = 7
  · have parity : ((yv % 2 == 1) = (tag == 7)) ↔ (tag = 7 ↔ yv % 2 = 1) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact Iff.comm
    rw [ite_eq_right (not_not_intro mixed)]
    simp only [four_, mixed, false_or, true_and, true_implies, parity, and_assoc]
  · have no : ¬(tag = 4 ∨ tag = 6 ∨ tag = 7) := fun h => h.elim four_ mixed
    rw [ite_eq_left mixed]
    exact ite_eq_right fun h => no h.1

end BtcLean.Impl.ISA.RV64.CoreSecp
