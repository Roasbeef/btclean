import BtcLean.Impl.ISA.RV64.Chain.BtcdTxBaseSize
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxLast
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxMap
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxSpends
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxValues
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict

/-!
  # btcd's transaction check on RV64

  The function blockchain.CheckTransactionSanity returns nil exactly when the
  transaction satisfies `Tx.CheckTransaction`. Otherwise it returns a RuleError.
  The size without witnesses must fit in a Go int.

  Checked claims:
  * `leads_txSanity`: the linked machine code decides the rule.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory} {cost : Nat}

/-- An error is the right verdict when the rule fails. -/
theorem TxError.verdict {at_ : Word} (h : TxError G S r m cost at_) {accept : Prop}
    (wrong : ¬accept) {q : Nat → Word} {heap : Memory} (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdSanityRV64.image heap)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551032#64) G.deep
      [(r 2 + 18446744073709551032#64, 584), (r 2 + 8#64, 8)]
      [(r 2 + 18446744073709551032#64, 584), (r 2 + 8#64, 8)] [] (3 * G.fee) heap)
    (link : readLE heap (r 2 + 18446744073709551032#64) 8 = r 1)
    (top : q 2 = r 2 + 18446744073709551032#64) (thread : q 27 = G.thread) :
    Leads G.p G.lib ⟨at_, q, heap⟩
      (Returned G ⟨btcdRV64TxSanityBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q _ =>
        Verdict accept (q 10)) :=
  (h jumps code now link top thread).mono fun _ back => { back with out := .no wrong back.out }

/-- The same for the state between two parts. -/
theorem TxState.verdict {at_ : Word} (h : TxError G S r m cost at_) {accept : Prop}
    (wrong : ¬accept) {tx self : Word} {q : Nat → Word} {heap : Memory}
    (st : TxState G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551032#64) tx self (r 1)
      (3 * G.fee) q heap) :
    Leads G.p G.lib ⟨at_, q, heap⟩
      (Returned G ⟨btcdRV64TxSanityBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q _ =>
        Verdict accept (q 10)) := by
  obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
  simp only [BitVec.add_assoc, addLiterals] at now
  exact h.verdict wrong jumps code now link top thread

set_option maxRecDepth 65536 in
/-- CheckTransactionSanity decides the rule for a transaction. -/
theorem leads_txSanity (rt : Runtime G) (gl : Globals G S) (lib : BlockLibrary G)
    (sets : SetLibrary G V) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m) (code : Linked G.p BtcdSanityRV64.image m) {tx : Tx}
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] (G.deep + 584)
      (4 * G.fee + V.total (slots tx).length))
    (slot : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (outer : Shown G.p.readable 8 (r 10, 8)) (outer' : Within S.I (r 10, 8))
    (at_ : TxAt G S (S.data (r 10)) tx) (small : tx.strippedSize < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64TxSanityBase, r, m⟩
      (Returned G ⟨btcdRV64TxSanityBase, r, m⟩ [(r 2 + 8#64, 8)]
        (4 * G.fee + V.total (slots tx).length) fun q _ => Verdict tx.CheckTransaction (q 10)) := by
  have shown := at_.shown
  have own := at_.own
  have insLen := at_.ins.len
  have insLt := at_.ins.small
  have outsLen := at_.outs.len
  have outsLt := at_.outs.small
  simp only [BitVec.add_assoc, addLiterals] at insLen outsLen
  have spends : ((slots tx).map fun s => s.input.prevout) = tx.body.spends := by
    rw [TxBody.spends, ← slots_inputs, List.map_map]
    rfl
  go_start 584
  have none {n : Nat} (lt : n < 2 ^ 63) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  go_run
  refine leads_branch (fun zero => ?_) fun some => ?_
  · rw [none insLt] at zero
    refine TxError.verdict (txError_noInputs rt gl frame link thread) (fun ok => ok.1 ?_) jumps code
      (by go_state) ?_ ?_ ?_
    case refine_4 => rwa [← slots_inputs, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
    all_goals tx_fact
  rw [none insLt] at some
  go_run
  refine leads_branch (fun zero => ?_) fun some' => ?_
  · rw [none outsLt] at zero
    refine TxError.verdict (txError_noOutputs rt gl frame link thread) (fun ok => ok.2.1 ?_) jumps code
      (by go_state) ?_ ?_ ?_
    case refine_4 => rwa [← List.length_eq_zero_iff]
    all_goals tx_fact
  go_run
  go_call leads_txBaseSize with q heap size
  have thr := thread
  clear thread
  rename_i top thread
  go_run
  have int : (BitVec.ofNat 64 tx.strippedSize).toInt = tx.strippedSize := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
  rw [int]
  refine leads_branch (fun large => ?_) fun fits => ?_
  · refine TxError.verdict (txError_size rt gl frame link thr) (fun ok => ?_) jumps code
      (by go_state) (by tx_fact) (by tx_fact) (by tx_fact)
    have := ok.2.2.1
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at this
    omega
  go_run 350
  refine leads_txValues gl code still outsLt tx.body.outputs.val (i := 0) (t := 0) (by omega)
    (by tx_fact) (by tx_fact) (by tx_fact) (by omega)
    (by simpa only [↓readPut, readKnown] using at_.outputs) (fun bad u at' mem kept => ?_)
    fun money u kept => ?_
  · rw [Nat.zero_add] at bad
    have wrong : ¬tx.CheckTransaction := fun ok => bad ok.2.2.2.1
    have top := (kept 2 (by simp)).trans (by tx_fact : _ = r 2 + 18446744073709551032#64)
    have thread := (kept 27 (by simp)).trans (by tx_fact : _ = G.thread)
    rcases mem with rfl | rfl | rfl | rfl
    · exact TxError.verdict (txError_negative rt gl frame link thr) wrong jumps code
        (by go_state) (by tx_fact) top thread
    · exact TxError.verdict (txError_value rt gl frame link thr) wrong jumps code
        (by go_state) (by tx_fact) top thread
    · exact TxError.verdict (txError_overflow rt gl frame link thr) wrong jumps code
        (by go_state) (by tx_fact) top thread
    · exact TxError.verdict (txError_sum rt gl frame link thr) wrong jumps code
        (by go_state) (by tx_fact) top thread
  rw [Nat.zero_add] at money
  have top := (kept 2 (by simp)).trans (by tx_fact : _ = r 2 + 18446744073709551032#64)
  have thread := (kept 27 (by simp)).trans (by tx_fact : _ = G.thread)
  have slot : Owned G.p.readable G.p.writable 8
      (r 2 + 18446744073709551032#64 + 592#64, 8) := by
    simpa only [BitVec.add_assoc, addLiterals] using slot
  have st : TxState G S ⟨r 2, [(r 2 + 8#64, 8)], 4 * G.fee + V.total (slots tx).length, m⟩
      (r 2 + 18446744073709551032#64) (S.data (r 10)) (r 10) (r 1)
      (3 * G.fee + (V.total (slots tx).length - 0) + G.fee) u heap := by
    refine ⟨by go_state, jumps, code, top, thread, by tx_fact, by tx_fact, ?_⟩
    simp only [BitVec.add_assoc, addLiterals, readMemory]
  refine leads_txMap lib gl sets frame shown own insLen st fun v heap at5 at6 at7 at8 size map st =>
    leads_txSpends sets frame insLt le_rfl (slots tx) [] st .nil map (by simp) at5 at7 at8 ?_ size
      List.nodup_nil (fun bad w heap st => ?_) fun good w heap at5 st => ?_
  · rw [at6]
    exact at_.inputs
  · exact st.verdict (txError_double rt gl frame link thr) fun ok => bad (by
      rw [List.nil_append, spends]
      exact ok.2.2.2.2.1)
  rw [List.nil_append, spends] at good
  refine leads_txLast lib gl frame slot outer outer' rfl at_ (by simpa using some) st at5
    (fun bad w heap at' mem st => ?_) fun last w heap st => ?_
  · have wrong : ¬tx.CheckTransaction := fun ok => bad ok.2.2.2.2.2
    rcases mem with rfl | rfl
    · exact st.verdict (txError_script rt gl frame link thr) wrong
    · exact st.verdict (txError_null rt gl frame link thr) wrong
  obtain ⟨now, jumps, code, top, thread, back, -, -⟩ := st
  simp only [BitVec.add_assoc, addLiterals] at now
  have still := now.world.still
  have skirts := now.skirts
  clear jumps
  go_run
  go_return
  refine .yes ⟨?_, ?_, ?_, money, good, last⟩ (by tx_fact)
  · rwa [Tx.InputsNonempty, ← slots_inputs, Ne, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
  · rwa [Tx.OutputsNonempty, Ne, ← List.length_eq_zero_iff, ← none outsLt]
  · simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight]
    omega

end BtcLean.Impl.ISA.RV64.Chain
