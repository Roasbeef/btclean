import BtcLean.Impl.ISA.RV64.Chain.BtcdCountTx
import BtcLean.Impl.ISA.X86.Chain.BtcdCountScript
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed

/-!
  # btcd's count of the signature operations of a transaction on x86-64

  Checked claims:
  * `leads_countInputs`, `leads_countOutputs`: the loops over the two kinds of scripts.
  * `leads_countTx`: the function `CountSigOps` returns the legacy count of the consensus rules.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Pointers InputAt OutputAt TxAt count_lt)
open BtcLean.Impl.ISA.RV64.Chain (ShortScripts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {f : Flags} {fs : Word}
  {cost : Nat}

/-- The function CountSigOps can go on with the registers `q` and the memory `heap`. It
still pays `k`. -/
structure CountsState (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (cost k : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S ⟨u 4, [], cost, start⟩ (u 4 + 18446744073709551520#64) (G.deep + 248)
    [(u 4 + 18446744073709551520#64, 96)] [(u 4 + 18446744073709551520#64, 96), (u 4, 8)] [] k heap
  /-- The functions are loaded. -/
  code : Linked G.p BtcdSigOpsAMD64.image heap
  /-- The registers and the saved words. -/
  mid : Midway G 88 u start q heap

set_option hygiene false in
/-- Prove the state of the function. -/
local macro "counts_state" : tactic => `(tactic|
  exact ⟨by first | with_reducible assumption | go_state, code, by xgo_midway⟩)

set_option maxRecDepth 65536 in
/-- The loop over the inputs adds the counts of their scripts to RCX. -/
theorem leads_countInputs {post : State → Prop} {a d : Word} {n : Nat}
    (small : n < 2 ^ 63) (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [] [] (G.deep + 344) cost)
    (xs : List SegwitInput) {k : Nat}
    (state : CountsState G S u start cost (2 * G.fee * xs.length + k) r m)
    (slot : readLE m (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 n)
    (self : readLE m (u 4 + 18446744073709551584#64) 8 = a)
    (array : readLE m (u 4 + 18446744073709551600#64) 8 = d)
    {i t : Nat} (count : i + xs.length = n)
    (at2 : r 2 = a) (len : r 8 = BitVec.ofNat 64 n) (index : r 0 = BitVec.ofNat 64 i)
    (base : r 6 = d) (total : r 1 = BitVec.ofNat 64 t)
    (rows : Pointers G.base S (InputAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (short : ∀ x ∈ xs, x.input.scriptSig.code.val.length < 2 ^ 31)
    (next : ∀ q g heap,
      q 1 = BitVec.ofNat 64
        (t + (xs.map fun x => sigOpCount false x.input.scriptSig.code.val).sum) →
      q 2 = a → CountsState G S u start cost k q heap →
      Leads G.p G.lib ⟨0x7c2459#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c2454#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i t with
  | nil =>
    obtain ⟨now, code, mid⟩ := state
    rw [List.length_nil, Nat.mul_zero, Nat.zero_add] at now
    xgo_resume 88
    xgo_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r _ m (by simpa using total) at2 (by counts_state)
  | cons x xs ih =>
    obtain ⟨now, code, mid⟩ := state
    obtain ⟨shown, inside, one, rest⟩ := rows_cons rows
    rw [List.length_cons] at count
    rw [List.length_cons, Nat.mul_succ] at now
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    obtain ⟨⟨size, _, cap, space, roomy, big⟩, text⟩ := one.script
    simp only [BitVec.add_assoc, addLiterals] at size space
    xgo_resume 88
    xgo_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    xgo_run
    xgo_call leads_countScript (accurate := false) (cap := cap) rt lib table with q heap counted
    · exact short x List.mem_cons_self
    xgo_run 116
    refine ih (by counts_state) (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]) (i := i + 1)
      (t := t + sigOpCount false x.input.scriptSig.code.val) (by omega) (by xtx_fact)
      (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (rows_next rest)
      (fun y mem => short y (List.mem_cons_of_mem _ mem)) (fun q g heap done => next q g heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- The loop over the outputs adds the counts of their scripts to RCX. -/
theorem leads_countOutputs {post : State → Prop} {d : Word} {n : Nat}
    (small : n < 2 ^ 63) (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [] [] (G.deep + 344) cost)
    (xs : List TxOut) {k : Nat}
    (state : CountsState G S u start cost (2 * G.fee * xs.length + k) r m)
    (slot : readLE m (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 n)
    (array : readLE m (u 4 + 18446744073709551592#64) 8 = d)
    {i t : Nat} (count : i + xs.length = n)
    (len : r 2 = BitVec.ofNat 64 n) (index : r 0 = BitVec.ofNat 64 i)
    (base : r 6 = d) (total : r 1 = BitVec.ofNat 64 t)
    (rows : Pointers G.base S (OutputAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (short : ∀ x ∈ xs, x.scriptPubKey.code.val.length < 2 ^ 31)
    (next : ∀ q g heap,
      q 1 = BitVec.ofNat 64 (t + (xs.map fun x => sigOpCount false x.scriptPubKey.code.val).sum) →
      CountsState G S u start cost k q heap →
      Leads G.p G.lib ⟨0x7c24b0#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c24ab#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i t with
  | nil =>
    obtain ⟨now, code, mid⟩ := state
    rw [List.length_nil, Nat.mul_zero, Nat.zero_add] at now
    xgo_resume 88
    xgo_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r _ m (by simpa using total) (by counts_state)
  | cons x xs ih =>
    obtain ⟨now, code, mid⟩ := state
    obtain ⟨shown, inside, one, rest⟩ := rows_cons rows
    rw [List.length_cons] at count
    rw [List.length_cons, Nat.mul_succ] at now
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    obtain ⟨⟨size, _, cap, space, roomy, big⟩, text⟩ := one.script
    simp only [BitVec.add_assoc, addLiterals] at size space
    xgo_resume 88
    xgo_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    xgo_run
    xgo_call leads_countScript (accurate := false) (cap := cap) rt lib table with q heap counted
    · exact short x List.mem_cons_self
    xgo_run 203
    refine ih (by counts_state) (by simp only [readMemory]) (by simp only [readMemory])
      (i := i + 1) (t := t + sigOpCount false x.scriptPubKey.code.val) (by omega) (by xtx_fact)
      (by xtx_fact) (by xtx_fact) (by xtx_fact) (rows_next rest)
      (fun y mem => short y (List.mem_cons_of_mem _ mem)) (fun q g heap done => next q g heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- What the function can take from the heap. -/
def countCost (G : Program) (tx : Tx) : Nat :=
  2 * G.fee * (tx.body.inputs.val.length + tx.body.outputs.val.length)

set_option maxRecDepth 65536 in
/-- The transaction is behind the pointer in the structure at RAX. -/
theorem leads_countTx (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (code : Linked G.p BtcdSigOpsAMD64.image m)
    {tx : Tx} (ready : Ready G S r m [] [] (G.deep + 344) (countCost G tx))
    (box_shown : Shown (reads G.p) 8 (r 0, 8)) (box_own : Within S.I (r 0, 8))
    (at_ : TxAt G.base S (S.data (r 0)) tx) (short : ShortScripts tx) :
    Leads G.p G.lib ⟨btcdAMD64CountTxBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CountTxBase, r, f, m, fs⟩
      [] (countCost G tx) fun q _ => q 0 = BitVec.ofNat 64 tx.legacySigOpCount) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have own := at_.own
  have ins := at_.ins.len
  have outs := at_.outs.len
  simp only [BitVec.add_assoc, addLiterals] at ins outs
  xgo_start 88
  xgo_run 116
  have cost : countCost G tx = 2 * G.fee * (slots tx).length +
      (2 * G.fee * tx.body.outputs.val.length + 0) := by
    rw [countCost, slots_length, Nat.mul_add, Nat.add_zero]
  refine leads_countInputs (a := S.data (r 0))
    (k := 2 * G.fee * tx.body.outputs.val.length + 0) at_.ins.small rt lib table ready (slots tx)
    (cost ▸ by counts_state) (by simp only [readMemory]) (by simp only [readMemory])
    (by simp only [readMemory]) (i := 0) (t := 0) (by omega) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (by xtx_fact) (rows_first at_.inputs)
    (fun x mem => short.1 _ (slots_inputs tx ▸ List.mem_map_of_mem mem)) ?_
  clear now still skirts
  intro q g heap total self ⟨now, code, mid⟩
  xgo_resume 88
  xgo_run 203
  refine leads_countOutputs (k := 0) at_.outs.small rt lib table ready
    tx.body.outputs.val (by counts_state) (by simp only [readMemory]) (by simp only [readMemory])
    (i := 0)
    (t := 0 + ((slots tx).map fun x => sigOpCount false x.input.scriptSig.code.val).sum)
    (by omega) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (rows_first at_.outputs) short.2 ?_
  clear now code mid still skirts
  intro v g heap total ⟨now, code, mid⟩
  xgo_resume 88
  xgo_run
  have eq : ((slots tx).map fun x => sigOpCount false x.input.scriptSig.code.val).sum =
      (tx.body.inputs.val.map fun i => sigOpCount false i.scriptSig.code.val).sum := by
    rw [← slots_inputs tx, List.map_map]
    rfl
  xgo_return
  rw [Nat.zero_add, eq]
  rfl

end BtcLean.Impl.ISA.X86.Chain
