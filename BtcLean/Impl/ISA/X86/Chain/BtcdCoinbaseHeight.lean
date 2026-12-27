import BtcLean.Impl.ISA.BlockRules.ReadHeight
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.X86.Chain.BtcdJudgeHeight
import BtcLean.Impl.ISA.X86.Chain.BtcdTxErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessCompare

/-!
  # btcd's ExtractCoinbaseHeight on x86-64

  The function reads the height at the start of the script of the coinbase. Then it tests that
  the script starts with the push of this height.

  Checked claims:
  * `leads_coinbaseHeight`: the function returns a number whose push starts the script, or the
    script starts with no height.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Text BoxAt count_lt count_ne_zero)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {script : List UInt8} {tx : Tx}

/-- The result of ExtractCoinbaseHeight. RAX has the height and RBX the first word of the
error. -/
def HeightRead (script : List UInt8) (q : Nat → Word) : Prop :=
  (q 3 = 0#64 ∧ ∃ v : Int, -2 ^ 31 ≤ v ∧ v < 2 ^ 31 ∧ (q 0).setWidth 32 = BitVec.ofInt 32 v ∧
    pushInt64 v <+: script) ∨
  (q 3 = ruleErrorTable ∧ ∀ h < 2 ^ 31, ¬coinbaseHeightPrefix h <+: script)

/-- The number at the start of the script is the only height that the script can start with. -/
private theorem heightRead {op : UInt8} {rest : List UInt8} {q : Nat → Word} {w : Nat}
    (zero : op.toNat ≠ 0) (small : ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96))
    (word : Script.ScriptNum.littleEndianValue (rest.take (min op.toNat 4)) = w)
    (h : (q 3 = 0#64 ∧ q 0 = BitVec.ofNat 64 w ∧
        pushInt64 (BitVec.ofNat 32 w).toInt <+: op :: rest) ∨
      (q 3 = ruleErrorTable ∧ ¬pushInt64 (BitVec.ofNat 32 w).toInt <+: op :: rest)) :
    HeightRead (op :: rest) q := by
  refine h.imp (fun ⟨nil, value, pre⟩ => ⟨nil, _, BitVec.le_toInt (BitVec.ofNat 32 w),
    BitVec.toInt_lt, ?_, pre⟩) fun ⟨table, no⟩ => ⟨table, fun h high pre => no ?_⟩
  · rw [value, BitVec.ofInt_toInt, BitVec.setWidth_ofNat_of_le (by decide)]
  · have same := word.symm.trans (push_read zero small high pre)
    subst same
    rwa [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ofNat]
    omega

/-- One byte of a byte string. -/
private theorem byte_read {a y : Word} {xs : List UInt8} (h : Symbolic.Bytes m a xs) (i : Nat)
    (lt : i < xs.length) (at_ : a + BitVec.ofNat 64 i = y) :
    readLE m y 1 = BitVec.ofNat 64 xs[i].toNat := by
  rw [← at_, Btcd.RiscV.readByte, h i lt]
  apply BitVec.eq_of_toNat_eq
  have := xs[i].toNat_lt
  simp

/-- The function loads the four bytes with one instruction. -/
private theorem join_four {y : Word} {a b c d : Nat} (la : a < 256) (lb : b < 256) (lc : c < 256)
    (ld : d < 256) (one : readLE m y 1 = BitVec.ofNat 64 a)
    (two : readLE m (y + 1#64) 1 = BitVec.ofNat 64 b)
    (three : readLE m (y + 2#64) 1 = BitVec.ofNat 64 c)
    (four : readLE m (y + 3#64) 1 = BitVec.ofNat 64 d) :
    readLE m y 4 = BitVec.ofNat 64 (d * 2 ^ 24 + (c * 2 ^ 16 + (b * 2 ^ 8 + a))) := by
  have byte {z : Word} {n : Nat} (lt : n < 256) (h : readLE m z 1 = BitVec.ofNat 64 n) :
      m z = BitVec.ofNat 8 n := by
    rw [Btcd.RiscV.readByte] at h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega
  have one' : m (y + BitVec.ofNat 64 0) = _ := (congrArg m (BitVec.add_zero y)).trans (byte la one)
  have two' : m (y + BitVec.ofNat 64 1) = _ := byte lb two
  have three' : m (y + BitVec.ofNat 64 2) = _ := byte lc three
  have four' : m (y + BitVec.ofNat 64 3) = _ := byte ld four
  apply BitVec.eq_of_toNat_eq
  rw [readLE_toNat _ _ (by decide)]
  simp only [number, one', two', three', four', BitVec.toNat_ofNat]
  omega

/-- The function has zeroed the four bytes and copied `data` over the first ones. -/
private theorem loaded {y : Word} {data : List UInt8} (few : data.length ≤ 4)
    (front : Symbolic.Bytes m y data) (back : ∀ i < 4, data.length ≤ i →
      readLE m (y + BitVec.ofNat 64 i) 1 = 0#64) :
    Script.ScriptNum.littleEndianValue data < 2 ^ 32 ∧
      readLE m y 4 = BitVec.ofNat 64 (Script.ScriptNum.littleEndianValue data) := by
  have byte (i : Nat) (lt : i < 4) : readLE m (y + BitVec.ofNat 64 i) 1 =
      BitVec.ofNat 64 (data.getD i 0).toNat := by
    by_cases inside : i < data.length
    · rw [byte_read front i inside rfl, List.getD_eq_getElem _ _ inside]
    · rw [back i lt (Nat.not_lt.mp inside), List.getD_eq_default _ _ (Nat.not_lt.mp inside)]
      rfl
  have first := byte 0 (by decide)
  rw [BitVec.add_zero] at first
  have value : Script.ScriptNum.littleEndianValue data = (data.getD 3 0).toNat * 2 ^ 24 +
      ((data.getD 2 0).toNat * 2 ^ 16 +
        ((data.getD 1 0).toNat * 2 ^ 8 + (data.getD 0 0).toNat)) := by
    match data, few with
    | [], _ => rfl
    | [x], _ => simp [Script.ScriptNum.littleEndianValue]
    | [x, y], _ => simp [Script.ScriptNum.littleEndianValue]; omega
    | [x, y, z], _ => simp [Script.ScriptNum.littleEndianValue]; omega
    | [x, y, z, t], _ => simp [Script.ScriptNum.littleEndianValue]; omega
  have h0 := (data.getD 0 0).toNat_lt
  have h1 := (data.getD 1 0).toNat_lt
  have h2 := (data.getD 2 0).toNat_lt
  have h3 := (data.getD 3 0).toNat_lt
  rw [value]
  exact ⟨by omega, join_four h0 h1 h2 h3 first (byte 1 (by decide)) (byte 2 (by decide))
    (byte 3 (by decide))⟩

set_option maxRecDepth 65536 in
/-- The script starts with the opcode `op`. The function copies the bytes of the height. -/
private theorem leads_copyHeight {q : Nat → Word} {g : Flags} {heap : Memory}
    (libs : HeightLibs G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 480 + 128) (7 * G.fee + 34))
    (code : Linked G.p BtcdBlockContextAMD64.image heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], 7 * G.fee + 34, m⟩
      (r 4 + 18446744073709551488#64) (G.deep + 480)
      [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8)]
      [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8), (r 4, 8)] [] (7 * G.fee + 34) heap)
    (mid : Midway G 120 r m q heap) {p : Word} {op : UInt8} {rest : List UInt8}
    (at0 : q 0 = BitVec.ofNat 64 op.toNat) (at1 : q 1 = BitVec.ofNat 64 (rest.length + 1))
    (at2 : q 2 = p + 1#64) (at3 : q 3 = p) (small : rest.length + 1 < 2 ^ 63)
    (text : Text G.base S p (op :: rest)) (zero : op.toNat ≠ 0)
    (large : ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96)) (enough : op.toNat ≤ rest.length) :
    Leads G.p G.lib ⟨0x7c3376#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CoinbaseHeightBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)]
        (7 * G.fee + 34) fun q _ => HeightRead (op :: rest) q) := by
  have read (q : Nat → Word) {w : Nat} := heightRead (rest := rest) (q := q) (w := w) zero large
  have op_lt := op.toNat_lt
  have behind : Text G.base S (p + 1#64) (rest.take (min op.toNat 4)) := by
    have := Text.right (xs := [op]) text
    exact Text.left (ys := rest.drop (min op.toNat 4)) (by rwa [List.take_append_drop])
  have length : (rest.take (min op.toNat 4)).length = min op.toNat 4 := by
    rw [List.length_take]
    omega
  have four : (if (BitVec.ofNat 64 op.toNat).toInt < 4 then BitVec.ofNat 64 op.toNat
      else 4#64) = BitVec.ofNat 64 (min op.toNat 4) := by
    have same : (BitVec.ofNat 64 op.toNat).toInt < 4 ↔ op.toNat < 4 :=
      count_lt (b := 4) (by omega) (by decide)
    by_cases less : op.toNat < 4
    · rw [ite_eq_left (same.mpr less), Nat.min_eq_left (by omega)]
    · rw [ite_eq_right (same.not.mpr less), Nat.min_eq_right (by omega)]
  generalize rest.take (min op.toNat 4) = data at *
  generalize eq : min op.toNat 4 = k at *
  have some : 1 ≤ k := by omega
  have few : k ≤ 4 := by omega
  clear eq
  xgo_resume 120
  have differ : r 4 + 18446744073709551536#64 ≠ p + 1#64 := fun eq =>
    now.skirts _ (.head _) (p + 1#64) (behind.own _ (by
      change ((p + 1#64) - (p + 1#64)).toNat < _
      rw [BitVec.sub_self, length]
      change 0 < _
      omega)) (by
      rw [← eq]
      change ((r 4 + 18446744073709551536#64) - (r 4 + 18446744073709551488#64)).toNat < 128
      bv_omega)
  xgo_run
  rw [four, ite_eq_right differ]
  xgo_run
  interval_cases k
  all_goals
    xgo_call leads_moveText libs.rt (bytes := data) _ (by simp only [↓readPut]) (by decide) _ behind
      length with v heap copy
    have ⟨below', value⟩ := loaded (by omega) copy fun i lt le => by
      rw [length] at le
      interval_cases i <;>
        first
        | omega
        | (simp only [BitVec.add_assoc, addLiterals, readMemory]; rfl)
    xgo_run 190
    refine (leads_judgeHeight libs ready code (by go_state) (by xgo_midway) (by xtx_fact)
      (by simp only [↓readPut, List.length_cons]) (by rwa [List.length_cons]) text below'
      value).mono fun s back => back.imp fun q heap h => read q rfl h

set_option maxRecDepth 65536 in
/-- ExtractCoinbaseHeight gets the coinbase transaction. -/
theorem leads_coinbaseHeight (libs : HeightLibs G S)
    (code : Linked G.p BtcdBlockContextAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 480 + 128) (7 * G.fee + 34))
    (at_ : BoxAt G.base S (r 0) tx)
    {first : TxIn} {more : List TxIn} (some : tx.body.inputs.val = first :: more) :
    Leads G.p G.lib ⟨btcdAMD64CoinbaseHeightBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CoinbaseHeightBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)]
        (7 * G.fee + 34) fun q _ => HeightRead first.scriptSig.code.val q) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have own := at_.own
  obtain ⟨shown1, own1, -, ins, inputs, -, -, -⟩ := at_.msg
  replace shown1 : Shown (reads G.p) 8 _ := shown1
  rcases slots_ : slots tx with _ | ⟨x, xs⟩
  · have := slots_inputs tx
    rw [slots_, some] at this
    cases this
  have firstInput : x.input = first := by
    have := slots_inputs tx
    rw [slots_, some] at this
    exact (List.cons.inj this).1
  subst firstInput
  rw [slots_] at ins inputs
  have insLen := ins.len
  have lt := ins.small
  obtain ⟨shown2, own2, input, -⟩ := inputs
  replace shown2 : Shown (reads G.p) 8 _ := shown2
  have shown3 : Shown (reads G.p) 8 _ := input.shown
  have own3 := input.own
  obtain ⟨⟨len, short, cap, capEq, enough, capShort⟩, text⟩ := input.script
  simp only [BitVec.add_assoc, addLiterals] at insLen shown2 own2 shown3 own3 len capEq text
  generalize x.input.scriptSig.code.val = script at *
  obtain ⟨p, ptr⟩ : ∃ p, S.data (S.data (S.data (S.data (r 0) + 8#64)) + 40#64) = p := ⟨_, rfl⟩
  rw [ptr] at text
  change readLE S.start (readLE S.start (readLE S.start (readLE S.start (r 0) 8 + 8#64) 8) 8 +
    40#64) 8 = p at ptr
  have type : Within S.I (0xa42ba0#64, 48) := libs.gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := libs.gl.ruleError.read 0 8 24 (by decide)
  have numbers : Within S.I (0xaf5e00#64, 2048) := libs.gl.numbers
  have numbers' : Shown (reads G.p) 8 (0xaf5e00#64, 2048) := libs.gl.numbersShown
  have rt := libs.rt
  have entry := ready
  xgo_start 120
  xgo_run
  have many : (BitVec.ofNat 64 (x :: xs).length).toNat = xs.length + 1 := by
    rw [BitVec.toNat_ofNat, List.length_cons]
    rw [List.length_cons] at lt
    omega
  rw [ite_eq_right (by rw [many]; omega)]
  xgo_run
  rcases script with _ | ⟨op, rest⟩
  · replace now := now.input numbers
    rw [List.length_nil, ite_eq_left rfl]
    xgo_run
    xgo_call rt.sprintf _ _ _ _ _ [(0xaf5e00#64, 2048)] 1 with v heap ⟨short, text, own⟩
    · xgo_prints
    · xgo_prints
    xgo_run
    xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
    xgo_run
    xgo_return
    exact .inr ⟨by xtx_fact, fun h _ pre => coinbaseHeightPrefix_ne_nil h (List.prefix_nil.mp pre)⟩
  rw [List.length_cons] at len short enough
  rw [ite_eq_right (count_ne_zero (by rw [List.length_cons]; omega) (by simp))]
  have shown4 : Shown (reads G.p) 1 _ := text.shown
  have own4 := text.own
  rw [List.length_cons] at shown4 own4 ⊢
  have byte : readLE S.start p 1 = BitVec.ofNat 64 op.toNat := by
    have := text.value 0 (by simp)
    rw [BitVec.add_zero] at this
    rw [Btcd.RiscV.readByte, this]
    apply BitVec.eq_of_toNat_eq
    simp
  have op_lt := op.toNat_lt
  xgo_run
  have wide : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 op.toNat)) =
      BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [wide]
  by_cases zero : BitVec.ofNat 64 op.toNat = 0#64
  · rw [ite_eq_left zero]
    obtain rfl : op = 0 := UInt8.toNat_inj.mp (by
      have := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat] at this
      change op.toNat = 0
      omega)
    xgo_run
    xgo_return
    exact .inl ⟨by xtx_fact, 0, by decide, by decide, rfl, push_zero rest⟩
  rw [ite_eq_right zero]
  have zero' : op.toNat ≠ 0 := fun h => zero (by rw [h])
  have opcode : (BitVec.ofNat 64 op.toNat + 18446744073709551535#64).toNat ≤ 15 ↔
      81 ≤ op.toNat ∧ op.toNat ≤ 96 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  xgo_run
  by_cases small : (BitVec.ofNat 64 op.toNat + 18446744073709551535#64).toNat ≤ 15
  · rw [ite_eq_left small]
    replace small := opcode.mp small
    xgo_run
    xgo_return
    refine .inl ⟨by xtx_fact, op.toNat - 80, by omega, by omega, ?_,
      push_opcode rest small.1 small.2⟩
    simp only [↓readPut]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right small]
  have large := opcode.not.mp small
  xgo_run
  have pred : BitVec.ofNat 64 (rest.length + 1) + 18446744073709551615#64 =
      BitVec.ofNat 64 rest.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [pred]
  by_cases less : (BitVec.ofNat 64 rest.length).toInt < (BitVec.ofNat 64 op.toNat).toInt
  · rw [ite_eq_left less]
    rw [count_lt (by omega) (by omega)] at less
    xgo_run
    xgo_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
    xgo_run
    xgo_call rt.sprintf _ _ _ _ _ [(u 0, 8)] 1 with v heap ⟨short, text, own⟩
    · xgo_prints
    · xgo_prints
    xgo_run
    xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
    xgo_run
    xgo_return
    exact .inr ⟨by xtx_fact, fun h high => push_short zero' large high less⟩
  rw [ite_eq_right less]
  rw [count_lt (by omega) (by omega)] at less
  have behind : BitVec.setWidth 64 (BitVec.setWidth 32 ((-(BitVec.ofNat 64 cap +
      18446744073709551615#64)).sshiftRight 63) &&& 1#32) = 1#64 := by
    have value : (-(BitVec.ofNat 64 cap + 18446744073709551615#64)).toInt = 1 - cap := by
      have : -(BitVec.ofNat 64 cap + 18446744073709551615#64) = BitVec.ofInt 64 (1 - cap) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_neg, BitVec.toNat_add, BitVec.toNat_ofInt]
        simp only [BitVec.toNat_ofNat]
        omega
      rw [this, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
    have ones : (-(BitVec.ofNat 64 cap + 18446744073709551615#64)).sshiftRight 63 =
        18446744073709551615#64 := by
      rw [← BitVec.toInt_inj, BitVec.toInt_sshiftRight, value, Int.shiftRight_eq_div_pow]
      change _ = (-1 : Int)
      omega
    rw [ones]
    rfl
  rw [behind]
  exact leads_copyHeight libs entry code (by go_state) (by xgo_midway) (by xtx_fact)
    (by xtx_fact) (by simp only [↓readPut]; exact BitVec.add_comm _ _) (by xtx_fact) short text
    zero' large (by omega)

end BtcLean.Impl.ISA.X86.Chain
