import BtcLean.Impl.ISA.BlockRules.ReadHeight
import BtcLean.Impl.ISA.RV64.Chain.BtcdJudgeHeight
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessCompare
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt

/-!
  # btcd's ExtractCoinbaseHeight on RV64

  The function reads the height at the start of the script of the coinbase. Then it tests that
  the script starts with the push of this height.

  Checked claims:
  * `leads_coinbaseHeight`: the function returns a number whose push starts the script, or the
    script starts with no height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {script : List UInt8} {n : Nat}
  {tx : Tx}

/-- The result of ExtractCoinbaseHeight. Register 10 has the height and register 11 the first
word of the error. -/
def HeightRead (script : List UInt8) (q : Nat → Word) : Prop :=
  (q 11 = 0#64 ∧ ∃ v : Int, -2 ^ 31 ≤ v ∧ v < 2 ^ 31 ∧ (q 10).setWidth 32 = BitVec.ofInt 32 v ∧
    pushInt64 v <+: script) ∨
  (q 11 = ruleErrorTable ∧ ∀ h < 2 ^ 31, ¬coinbaseHeightPrefix h <+: script)

/-- The number at the start of the script is the only height that the script can start with. -/
private theorem heightRead {op : UInt8} {rest : List UInt8} {q : Nat → Word} {w : Nat}
    (zero : op.toNat ≠ 0) (small : ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96))
    (word : Script.ScriptNum.littleEndianValue (rest.take (min op.toNat 4)) = w)
    (h : (q 11 = 0#64 ∧ q 10 = BitVec.ofNat 64 w ∧
        pushInt64 (BitVec.ofNat 32 w).toInt <+: op :: rest) ∨
      (q 11 = ruleErrorTable ∧ ¬pushInt64 (BitVec.ofNat 32 w).toInt <+: op :: rest)) :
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

/-- The address of a copied byte. -/
local macro "copied" : tactic => `(tactic|
  simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero])

private theorem length_four {xs : List UInt8} (length : xs.length = 4) :
    ∃ x y z t, xs = [x, y, z, t] := by
  match xs, length with
  | [x, y, z, t], _ => exact ⟨x, y, z, t, rfl⟩

set_option maxRecDepth 65536 in
/-- ExtractCoinbaseHeight gets the coinbase transaction. -/
theorem leads_coinbaseHeight (libs : HeightLibs G S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdBlockContextRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] (G.deep + 464 + 120) (7 * G.fee + 34))
    (at_ : BoxAt G S (r 10) tx)
    {first : TxIn} {more : List TxIn} (some : tx.body.inputs.val = first :: more) :
    Leads G.p G.lib ⟨btcdRV64CoinbaseHeightBase, r, m⟩
      (Returned G ⟨btcdRV64CoinbaseHeightBase, r, m⟩ [(r 2 + 8#64, 8)] (7 * G.fee + 34)
        fun q _ => HeightRead first.scriptSig.code.val q) := by
  have shown := at_.shown
  have own := at_.own
  obtain ⟨shown1, own1, -, ins, inputs, -, -, -⟩ := at_.msg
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
  have shown3 := input.shown
  have own3 := input.own
  obtain ⟨⟨len, short, cap, capEq, enough, capShort⟩, text⟩ := input.script
  simp only [BitVec.add_assoc, addLiterals] at insLen shown2 own2 shown3 own3 len capEq text
  generalize x.input.scriptSig.code.val = script at *
  obtain ⟨p, ptr⟩ : ∃ p, S.data (S.data (S.data (S.data (r 10) + 8#64)) + 40#64) = p := ⟨_, rfl⟩
  rw [ptr] at text
  change readLE S.start (readLE S.start (readLE S.start (readLE S.start (r 10) 8 + 8#64) 8) 8 +
    40#64) 8 = p at ptr
  have type : Within S.I (0x52c600#64, 48) := libs.gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := libs.gl.ruleError.read 0 8 24 (by decide)
  have rt := libs.rt
  go_start 120
  go_run
  rw [ite_eq_right (count_ne_zero (by omega) (by simp))]
  go_run
  rcases script with _ | ⟨op, rest⟩
  · have limits : Within S.I (0x5e0838#64, 1008) := libs.gl.scripts.own
    have limits' : Shown G.p.readable 8 (0x5e0838#64, 1008) := libs.gl.scriptsShown
    rw [List.length_nil, ite_eq_left rfl]
    go_hold limits
    go_run
    go_call rt.sprintf _ _ _ [(0x5e0838#64, 8)] 1 with v heap ⟨short, text, own⟩
    · go_prints
    · go_prints
    go_run
    go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
    go_run
    go_return
    exact .inr ⟨rfl, fun h _ pre => coinbaseHeightPrefix_ne_nil h (List.prefix_nil.mp pre)⟩
  rw [List.length_cons] at len short enough
  rw [ite_eq_right (count_ne_zero (by rw [List.length_cons]; omega) (by simp))]
  have shown4 := text.shown
  have own4 := text.own
  rw [List.length_cons] at shown4 own4 ⊢
  have byte : readLE S.start p 1 = BitVec.ofNat 64 op.toNat := by
    have := text.value 0 (by simp)
    rw [BitVec.add_zero] at this
    rw [Btcd.RiscV.readByte, this]
    apply BitVec.eq_of_toNat_eq
    simp
  have op_lt := op.toNat_lt
  go_run
  refine leads_branch (fun zero => ?_) fun zero => ?_
  · obtain rfl : op = 0 := UInt8.toNat_inj.mp (by
      have := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat] at this
      change op.toNat = 0
      omega)
    go_run
    go_return
    exact .inl ⟨rfl, 0, by decide, by decide, rfl, push_zero rest⟩
  have zero' : op.toNat ≠ 0 := fun h => zero (by rw [h])
  have opcode : (BitVec.ofNat 64 op.toNat + 18446744073709551535#64).toNat ≤ 15 ↔
      81 ≤ op.toNat ∧ op.toNat ≤ 96 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  go_run
  refine leads_branch (fun small => ?_) fun large => ?_
  · replace small := opcode.mp small
    go_run
    go_return
    refine .inl ⟨rfl, op.toNat - 80, by omega, by omega, ?_, push_opcode rest small.1 small.2⟩
    simp only [↓readPut]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt]
    simp only [BitVec.toNat_ofNat]
    omega
  replace large := opcode.not.mp large
  go_run
  have pred : BitVec.ofNat 64 (rest.length + 1) + 18446744073709551615#64 =
      BitVec.ofNat 64 rest.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [pred]
  refine leads_branch (fun less => ?_) fun fits => ?_
  · rw [count_lt (by omega) (by omega)] at less
    go_run
    go_call rt.convT64 _ _ _ with u heap ⟨some, held, unseen, box, value⟩
    go_run
    go_call rt.sprintf _ _ _ [(u 10, 8)] 1 with v heap ⟨short, text, own⟩
    · go_prints
    · go_prints
    go_run
    go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
    go_run
    go_return
    exact .inr ⟨rfl, fun h high => push_short zero' large high less⟩
  rw [count_lt (by omega) (by omega)] at fits
  have behind : BitVec.sshiftRight (0#64 - (BitVec.ofNat 64 cap + 18446744073709551615#64)) 63 &&&
      1#64 = 1#64 := by
    have value : (0#64 - (BitVec.ofNat 64 cap + 18446744073709551615#64)).toInt = 1 - cap := by
      have : 0#64 - (BitVec.ofNat 64 cap + 18446744073709551615#64) =
          BitVec.ofInt 64 (1 - cap) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofInt]
        simp only [BitVec.toNat_ofNat]
        omega
      rw [this, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
    have ones : BitVec.sshiftRight (0#64 - (BitVec.ofNat 64 cap + 18446744073709551615#64)) 63 =
        18446744073709551615#64 := by
      rw [← BitVec.toInt_inj, BitVec.toInt_sshiftRight, value, Int.shiftRight_eq_div_pow]
      change _ = (-1 : Int)
      omega
    rw [ones]
    rfl
  rw [behind]
  go_run
  refine leads_shared 0x2fa9f6#64 (fun u => u 2 = r 2 + 18446744073709551496#64 ∧
    u 27 = G.thread ∧ u 5 = 1#64 + p ∧ u 10 = BitVec.ofNat 64 (min op.toNat 4) ∧ u 11 = p ∧
    u 12 = BitVec.ofNat 64 (rest.length + 1) ∧ u 13 = BitVec.ofNat 64 cap) ?_ fun next => ?_
  · intro u ⟨top, thread', at5, at10, at11, at12, at13⟩
    have read (q : Nat → Word) {w : Nat} := heightRead (rest := rest) (q := q) (w := w) zero' large
    have behind : Text G S (1#64 + p) (rest.take (min op.toNat 4)) := by
      have := Text.right (xs := [op]) text
      rw [BitVec.add_comm]
      exact Text.left (ys := rest.drop (min op.toNat 4)) (by rwa [List.take_append_drop])
    have length : (rest.take (min op.toNat 4)).length = min op.toNat 4 := by
      rw [List.length_take]
      omega
    have differ : r 2 + 18446744073709551544#64 ≠ 1#64 + p := fun eq =>
      skirts _ (.head _) (1#64 + p) (behind.own _ (by
        change ((1#64 + p) - (1#64 + p)).toNat < _
        rw [BitVec.sub_self, length]
        change 0 < _
        omega)) (by
        rw [← eq]
        change ((r 2 + 18446744073709551544#64) - (r 2 + 18446744073709551496#64)).toNat < 120
        bv_omega)
    generalize rest.take (min op.toNat 4) = data at *
    generalize eq : min op.toNat 4 = k at *
    have some : 1 ≤ k := by omega
    have few : k ≤ 4 := by omega
    clear eq
    go_run
    rw [ite_eq_right differ]
    have jumps := jumps
    interval_cases k
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
      go_run
      go_call leads_moveText rt (bytes := [x]) (n := 1) with v heap copy
      go_run 164
      have x_lt := x.toNat_lt
      refine (leads_judgeHeight libs jumps code (by go_state) frame link thread
        (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
        (by simp only [↓readPut, List.length_cons]) (by rwa [List.length_cons]) text
        (by simp only [readMemory])
        (a := x.toNat) (b := 0) (c := 0) (d := 0)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ rfl).mono fun s back =>
          back.imp fun q heap h => read q ?_ h
      · exact byte_read copy 0 (by simp) (by copied)
      · simp only [readMemory]
        rfl
      · simp only [readMemory]
        rfl
      · simp only [readMemory]
        rfl
      · simp only [Script.ScriptNum.littleEndianValue]
        omega
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp length
      go_run
      go_call leads_moveText rt (bytes := [x, y]) (n := 2) with v heap copy
      go_run 164
      have x_lt := x.toNat_lt
      have y_lt := y.toNat_lt
      refine (leads_judgeHeight libs jumps code (by go_state) frame link thread
        (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
        (by simp only [↓readPut, List.length_cons]) (by rwa [List.length_cons]) text
        (by simp only [readMemory])
        (a := x.toNat) (b := y.toNat) (c := 0) (d := 0)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ rfl).mono fun s back =>
          back.imp fun q heap h => read q ?_ h
      · exact byte_read copy 0 (by simp) (by copied)
      · exact byte_read copy 1 (by simp) (by copied)
      · simp only [readMemory]
        rfl
      · simp only [readMemory]
        rfl
      · simp only [Script.ScriptNum.littleEndianValue]
        omega
    · obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp length
      go_run
      go_call leads_moveText rt (bytes := [x, y, z]) (n := 3) with v heap copy
      go_run 164
      have x_lt := x.toNat_lt
      have y_lt := y.toNat_lt
      have z_lt := z.toNat_lt
      refine (leads_judgeHeight libs jumps code (by go_state) frame link thread
        (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
        (by simp only [↓readPut, List.length_cons]) (by rwa [List.length_cons]) text
        (by simp only [readMemory])
        (a := x.toNat) (b := y.toNat) (c := z.toNat) (d := 0)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ rfl).mono fun s back =>
          back.imp fun q heap h => read q ?_ h
      · exact byte_read copy 0 (by simp) (by copied)
      · exact byte_read copy 1 (by simp) (by copied)
      · exact byte_read copy 2 (by simp) (by copied)
      · simp only [readMemory]
        rfl
      · simp only [Script.ScriptNum.littleEndianValue]
        omega
    · obtain ⟨x, y, z, t, rfl⟩ := length_four length
      go_run
      go_call leads_moveText rt (bytes := [x, y, z, t]) (n := 4) with v heap copy
      go_run 164
      have x_lt := x.toNat_lt
      have y_lt := y.toNat_lt
      have z_lt := z.toNat_lt
      have t_lt := t.toNat_lt
      refine (leads_judgeHeight libs jumps code (by go_state) frame link thread
        (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
        (by simp only [↓readPut, List.length_cons]) (by rwa [List.length_cons]) text
        (by simp only [readMemory])
        (a := x.toNat) (b := y.toNat) (c := z.toNat) (d := t.toNat)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ rfl).mono fun s back =>
          back.imp fun q heap h => read q ?_ h
      · exact byte_read copy 0 (by simp) (by copied)
      · exact byte_read copy 1 (by simp) (by copied)
      · exact byte_read copy 2 (by simp) (by copied)
      · exact byte_read copy 3 (by simp) (by copied)
      · simp only [Script.ScriptNum.littleEndianValue]
        omega
  have four' : (BitVec.ofNat 64 op.toNat).toInt < 4 ↔ op.toNat < 4 :=
    count_lt (b := 4) (by omega) (by decide)
  refine leads_branch (fun less => ?_) fun four => ?_
  · refine next _ ⟨by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut], ?_,
      by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut]⟩
    rw [four'] at less
    simp only [↓readPut]
    rw [Nat.min_eq_left (by omega)]
  · rw [four'] at four
    go_run 134
    refine next _ ⟨by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut], ?_,
      by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut]⟩
    simp only [↓readPut]
    rw [Nat.min_eq_right (by omega)]

end BtcLean.Impl.ISA.RV64.Chain
