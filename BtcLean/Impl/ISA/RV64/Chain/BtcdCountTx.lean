import BtcLean.Impl.ISA.RV64.Chain.BtcdCountScript
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Script.SigOps.Transaction

/-!
  # btcd's count of the signature operations of a transaction on RV64

  Checked claims:
  * `leads_countInputs`, `leads_countOutputs`: the loops over the two kinds of scripts.
  * `leads_countTx`: the function `CountSigOps` returns the legacy count of the consensus rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {A : Activation} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The loop over the inputs adds the counts of their scripts to X9. -/
theorem leads_countInputs {post : Btcd.RiscV.State → Prop} {sp back a : Word} {n : Nat}
    (small : n < 2 ^ 63) (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (xs : List SegwitInput) (frame : Owned G.p.readable G.p.writable 8 (sp, 80))
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    {k : Nat} (now : Now G S A sp (G.deep + 224) [(sp, 80)] [(sp, 80)] []
      (2 * G.fee * xs.length + k) m)
    (link : readLE m sp 8 = back) (slot : readLE m (sp + 56#64) 8 = BitVec.ofNat 64 n)
    (self : readLE m (sp + 64#64) 8 = a)
    {i t : Nat} (count : i + xs.length = n) (top : r 2 = sp) (thread : r 27 = G.thread)
    (at5 : r 5 = a) (len : r 7 = BitVec.ofNat 64 n) (index : r 8 = BitVec.ofNat 64 i)
    (total : r 9 = BitVec.ofNat 64 t) (rows : Pointers G S (InputAt G S) (r 6) xs)
    (short : ∀ x ∈ xs, x.input.scriptSig.code.val.length < 2 ^ 31)
    (next : ∀ q heap,
      q 9 = BitVec.ofNat 64
        (t + (xs.map fun x => sigOpCount false x.input.scriptSig.code.val).sum) →
      q 2 = sp → q 27 = G.thread → q 5 = a →
      Now G S A sp (G.deep + 224) [(sp, 80)] [(sp, 80)] [] k heap →
      Linked G.p BtcdJumpsRV64.image heap → Linked G.p BtcdSigOpsRV64.image heap →
      readLE heap sp 8 = back → Leads G.p G.lib ⟨0x2f9eac#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f9ea8#64, r, m⟩ post := by
  induction xs generalizing r m i t with
  | nil =>
    have still := now.world.still
    go_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r m (by simpa using total) top thread at5
      (by simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add] using now) jumps code link
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have still := now.world.still
    have skirts := now.skirts
    rw [List.length_cons] at count
    rw [List.length_cons, Nat.mul_succ] at now
    go_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    have shown' := one.shown
    have own' := one.own
    obtain ⟨⟨size, _, cap, space, roomy, big⟩, text⟩ := one.script
    simp only [BitVec.add_assoc, addLiterals] at size space
    go_run
    go_call leads_countScript (accurate := false) (cap := cap) rt lib table with q heap counted
    · exact short x List.mem_cons_self
    go_run 104
    refine ih jumps code (by go_state) (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]) (i := i + 1)
      (t := t + sigOpCount false x.input.scriptSig.code.val) (by omega) (by go_word) (by go_word)
      (by go_word) (by go_word) (by go_word) (by go_word)
      (by simpa only [↓readPut, readKnown] using rest)
      (fun y mem => short y (List.mem_cons_of_mem _ mem)) (fun u heap done => next u heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- The loop over the outputs adds the counts of their scripts to X9. -/
theorem leads_countOutputs {post : Btcd.RiscV.State → Prop} {sp back : Word} {n : Nat}
    (small : n < 2 ^ 63) (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (xs : List TxOut) (frame : Owned G.p.readable G.p.writable 8 (sp, 80))
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    {k : Nat} (now : Now G S A sp (G.deep + 224) [(sp, 80)] [(sp, 80)] []
      (2 * G.fee * xs.length + k) m)
    (link : readLE m sp 8 = back) (slot : readLE m (sp + 56#64) 8 = BitVec.ofNat 64 n)
    {i t : Nat} (count : i + xs.length = n) (top : r 2 = sp) (thread : r 27 = G.thread)
    (len : r 5 = BitVec.ofNat 64 n) (index : r 7 = BitVec.ofNat 64 i)
    (total : r 9 = BitVec.ofNat 64 t) (rows : Pointers G S (OutputAt G S) (r 6) xs)
    (short : ∀ x ∈ xs, x.scriptPubKey.code.val.length < 2 ^ 31)
    (next : ∀ q heap,
      q 9 = BitVec.ofNat 64 (t + (xs.map fun x => sigOpCount false x.scriptPubKey.code.val).sum) →
      q 2 = sp → q 27 = G.thread →
      Now G S A sp (G.deep + 224) [(sp, 80)] [(sp, 80)] [] k heap →
      Linked G.p BtcdJumpsRV64.image heap → Linked G.p BtcdSigOpsRV64.image heap →
      readLE heap sp 8 = back → Leads G.p G.lib ⟨0x2f9ef0#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f9eec#64, r, m⟩ post := by
  induction xs generalizing r m i t with
  | nil =>
    have still := now.world.still
    go_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r m (by simpa using total) top thread
      (by simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add] using now) jumps code link
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have still := now.world.still
    have skirts := now.skirts
    rw [List.length_cons] at count
    rw [List.length_cons, Nat.mul_succ] at now
    go_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    have shown' := one.shown
    have own' := one.own
    obtain ⟨⟨size, _, cap, space, roomy, big⟩, text⟩ := one.script
    simp only [BitVec.add_assoc, addLiterals] at size space
    go_run
    go_call leads_countScript (accurate := false) (cap := cap) rt lib table with q heap counted
    · exact short x List.mem_cons_self
    go_run 172
    refine ih jumps code (by go_state) (by simp only [readMemory]) (by simp only [readMemory])
      (i := i + 1)
      (t := t + sigOpCount false x.scriptPubKey.code.val) (by omega) (by go_word) (by go_word)
      (by go_word) (by go_word) (by go_word)
      (by simpa only [↓readPut, readKnown] using rest)
      (fun y mem => short y (List.mem_cons_of_mem _ mem)) (fun u heap done => next u heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- What the function can take from the heap. -/
def countCost (G : Program) (tx : Tx) : Nat :=
  2 * G.fee * (tx.body.inputs.val.length + tx.body.outputs.val.length)

/-- The scripts of the transaction are shorter than 2 GiB. -/
def ShortScripts (tx : Tx) : Prop :=
  (∀ i ∈ tx.body.inputs.val, i.scriptSig.code.val.length < 2 ^ 31) ∧
    ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31

set_option maxRecDepth 65536 in
/-- The transaction is behind the pointer in the structure at X10. -/
theorem leads_countTx (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    {tx : Tx} (ready : Ready G S r m [] [] (G.deep + 304) (countCost G tx))
    (box_shown : Shown G.p.readable 8 (r 10, 8)) (box_own : Within S.I (r 10, 8))
    (at_ : TxAt G S (S.data (r 10)) tx) (short : ShortScripts tx) :
    Leads G.p G.lib ⟨btcdRV64CountTxBase, r, m⟩ (Returned G ⟨btcdRV64CountTxBase, r, m⟩
      [] (countCost G tx) fun q _ => q 10 = BitVec.ofNat 64 tx.legacySigOpCount) := by
  have shown := at_.shown
  have own := at_.own
  have ins := at_.ins.len
  have outs := at_.outs.len
  simp only [BitVec.add_assoc, addLiterals] at ins outs
  go_start 80
  go_run 104
  have cost : countCost G tx = 2 * G.fee * (slots tx).length +
      (2 * G.fee * tx.body.outputs.val.length + 0) := by
    rw [countCost, slots_length, Nat.mul_add, Nat.add_zero]
  refine leads_countInputs (back := r 1) (a := S.data (r 10))
    (k := 2 * G.fee * tx.body.outputs.val.length + 0) at_.ins.small rt lib table (slots tx) frame
    jumps code
    (by go_state) (by simp only [readMemory]) (by simp only [readMemory])
    (by simp only [readMemory]) (i := 0) (t := 0) (by omega) (by go_word) (by go_word)
    (by go_word) (by go_word) (by go_word) (by go_word)
    (by simpa only [↓readPut, readKnown] using at_.inputs)
    (fun x mem => short.1 _ (slots_inputs tx ▸ List.mem_map_of_mem mem)) ?_
  intro q heap total top thread at5 now jumps code link
  have still := now.world.still
  have skirts := now.skirts
  go_run 172
  refine leads_countOutputs (back := r 1) (k := 0) at_.outs.small rt lib table
    tx.body.outputs.val frame jumps code
    (now.stores (by region)) (by simp only [readMemory]) (by simp only [readMemory])
    (i := 0)
    (t := 0 + ((slots tx).map fun x => sigOpCount false x.input.scriptSig.code.val).sum)
    (by omega) (by go_word) (by go_word)
    (by go_word) (by go_word) (by go_word)
    (by simpa only [↓readPut, readKnown] using at_.outputs) short.2 ?_
  intro v heap total top thread now jumps code link
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have eq : ((slots tx).map fun x => sigOpCount false x.input.scriptSig.code.val).sum =
      (tx.body.inputs.val.map fun i => sigOpCount false i.scriptSig.code.val).sum := by
    rw [← slots_inputs tx, List.map_map]
    rfl
  go_return
  rw [Nat.zero_add, eq]
  rfl

end BtcLean.Impl.ISA.RV64.Chain
