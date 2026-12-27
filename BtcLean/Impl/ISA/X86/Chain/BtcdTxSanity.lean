import BtcLean.Impl.ISA.X86.Chain.BtcdTxBaseSize
import BtcLean.Impl.ISA.X86.Chain.BtcdTxErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdTxLast
import BtcLean.Impl.ISA.X86.Chain.BtcdTxMap
import BtcLean.Impl.ISA.X86.Chain.BtcdTxSpends
import BtcLean.Impl.ISA.X86.Chain.BtcdTxValues
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # btcd's transaction check on x86-64

  The function blockchain.CheckTransactionSanity returns nil exactly when the
  transaction satisfies `Tx.CheckTransaction`. Otherwise it returns a RuleError.
  The size without witnesses must fit in a Go int.

  Checked claims:
  * `leads_txSanity`: the linked machine code decides the rule.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now SetView TxAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory} {cost : Nat}
  {f : Flags} {fs : Word}

/-- An error is the right verdict when the rule fails. -/
theorem TxError.verdict {at_ : Word} (h : TxError G S ⟨btcdAMD64TxSanityBase, r, f, m, fs⟩ cost at_)
    {accept : Prop} (wrong : ¬accept) {q : Nat → Word} {g : Flags} {heap : Memory}
    (code : Linked G.p BtcdSanityAMD64.image heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], cost, m⟩ (r 4 + 18446744073709551024#64) G.deep
      [(r 4 + 18446744073709551024#64, 592), (r 4 + 8#64, 8)]
      [(r 4 + 18446744073709551024#64, 592), (r 4 + 8#64, 8), (r 4, 8)] [] (3 * G.fee) heap)
    (mid : Midway G 584 r m q heap) :
    Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64TxSanityBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] cost fun q _ =>
        Verdict accept (q 0)) :=
  (h code now mid).mono fun _ back => { back with out := .no wrong back.out }

/-- The same for the state between two parts. -/
theorem TxState.verdict {at_ : Word} (h : TxError G S ⟨btcdAMD64TxSanityBase, r, f, m, fs⟩ cost at_)
    {accept : Prop} (wrong : ¬accept) {tx : Word} {q : Nat → Word} {g : Flags} {heap : Memory}
    (st : TxState G S r m cost tx (3 * G.fee) q heap) :
    Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64TxSanityBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] cost fun q _ =>
        Verdict accept (q 0)) :=
  h.verdict wrong st.code st.now st.mid

set_option maxRecDepth 65536 in
/-- CheckTransactionSanity decides the rule for a transaction. -/
theorem leads_txSanity (rt : Runtime G) (gl : Globals G S) (lib : BlockLibrary G)
    (sets : SetLibrary G V) (sizes : Linked G.p BtcdSizesAMD64.image m)
    (code : Linked G.p BtcdSanityAMD64.image m) {tx : Tx}
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592)
      (4 * G.fee + V.total (slots tx).length))
    (slot : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (outer : Shown (reads G.p) 8 (r 0, 8)) (outer' : Within S.I (r 0, 8))
    (at_ : TxAt G.base S (S.data (r 0)) tx) (small : tx.strippedSize < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64TxSanityBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxSanityBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)]
        (4 * G.fee + V.total (slots tx).length) fun q _ => Verdict tx.CheckTransaction (q 0)) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have own := at_.own
  have insLen := at_.ins.len
  have insLt := at_.ins.small
  have outsLen := at_.outs.len
  have outsLt := at_.outs.small
  simp only [BitVec.add_assoc, addLiterals] at insLen outsLen
  have spends : ((slots tx).map fun s => s.input.prevout) = tx.body.spends := by
    rw [TxBody.spends, ← slots_inputs, List.map_map]
    rfl
  have whole := ready
  xgo_start 584
  have none {n : Nat} (lt : n < 2 ^ 63) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  xgo_run
  refine leads_branch (fun zero => ?_) fun some => ?_
  · rw [none insLt] at zero
    refine TxError.verdict (txError_noInputs rt gl whole) (fun ok => ok.1 ?_) code (by go_state)
      (by xgo_midway)
    rwa [← slots_inputs, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
  rw [none insLt] at some
  xgo_run
  refine leads_branch (fun zero => ?_) fun some' => ?_
  · rw [none outsLt] at zero
    refine TxError.verdict (txError_noOutputs rt gl whole) (fun ok => ok.2.1 ?_) code (by go_state)
      (by xgo_midway)
    rwa [← List.length_eq_zero_iff]
  xgo_run
  xgo_call leads_txBaseSize with q heap size
  xgo_run
  have int : (BitVec.ofNat 64 tx.strippedSize).toInt = tx.strippedSize := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
  rw [int]
  refine leads_branch (fun large => ?_) fun fits => ?_
  · refine TxError.verdict (txError_size rt gl whole) (fun ok => ?_) code (by go_state)
      (by xgo_midway)
    have := ok.2.2.1
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at this
    omega
  xgo_run 448
  have st : ∀ {u : Nat → Word}, Midway G 584 r m u heap →
      TxState G S r m (4 * G.fee + V.total (slots tx).length) (S.data (r 0))
        (3 * G.fee + (V.total (slots tx).length - 0) + G.fee) u heap := fun mid =>
    ⟨by go_state, code, mid, by xtx_fact, by xtx_fact⟩
  refine leads_txValues whole outsLt tx.body.outputs.val (st (by xgo_midway)) (i := 0) (t := 0)
    (by omega) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by omega)
    (rows_first at_.outputs) (fun bad u g at' mem st => ?_) fun money u g st => ?_
  · rw [Nat.zero_add] at bad
    have wrong : ¬tx.CheckTransaction := fun ok => bad ok.2.2.2.1
    replace st : TxState G S r m (4 * G.fee + V.total (slots tx).length) (S.data (r 0))
        (3 * G.fee) u heap := { st with now := by have now := st.now; go_state }
    rcases mem with rfl | rfl | rfl | rfl
    · exact st.verdict (txError_negative rt gl whole) wrong
    · exact st.verdict (txError_value rt gl whole) wrong
    · exact st.verdict (txError_overflow rt gl whole) wrong
    · exact st.verdict (txError_sum rt gl whole) wrong
  rw [Nat.zero_add] at money
  refine leads_txMap lib sets whole shown own insLen st
    fun v g heap at0 at1 at2 at3 size array map st =>
    leads_txSpends sets whole insLt le_rfl (slots tx) [] st .nil map (by simp) at0 at1 at2 at3
      (rows_first at_.inputs) size array List.nodup_nil (fun bad w g heap st => ?_)
      fun good w g heap at0 st => ?_
  · exact st.verdict (txError_double rt gl whole) fun ok => bad (by
      rw [List.nil_append, spends]
      exact ok.2.2.2.2.1)
  rw [List.nil_append, spends] at good
  refine leads_txLast lib gl whole slot outer outer' rfl at_ (by simpa using some) st at0
    (fun bad w g heap at' mem st => ?_) fun last w g heap st => ?_
  · have wrong : ¬tx.CheckTransaction := fun ok => bad ok.2.2.2.2.2
    rcases mem with rfl | rfl
    · exact st.verdict (txError_script rt gl whole) wrong
    · exact st.verdict (txError_null rt gl whole) wrong
  obtain ⟨now, code, mid, -, -⟩ := st
  replace ready := whole
  xgo_resume 584
  xgo_run
  xgo_return
  refine .yes ⟨?_, ?_, ?_, money, good, last⟩ rfl
  · rwa [Tx.InputsNonempty, ← slots_inputs, Ne, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
  · rwa [Tx.OutputsNonempty, Ne, ← List.length_eq_zero_iff, ← none outsLt]
  · simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight]
    omega

end BtcLean.Impl.ISA.X86.Chain
