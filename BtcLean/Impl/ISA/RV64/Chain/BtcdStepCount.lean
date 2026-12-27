import BtcLean.Impl.ISA.RV64.Chain.StepTactic

/-!
  # The votes of a period in btcd on RV64

  At the end of a period of the vote, the function `thresholdStateTransition` walks back
  over the blocks of the period and counts the votes.

  Checked claims:
  * `leads_stepCount`: the loop ends with the number of votes in its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader}
  {t o g g' d b i : Word} {f : List (BitVec 8) → Word} {n period threshold : Nat} {F : SoftFork}
  {post : Btcd.RiscV.State → Prop} {k : Nat}

/-- A number that the code stores with 32 bits and loads again. -/
theorem stored_word {n : Nat} (small : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n >>> 0)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A number of 32 bits that the code loads. -/
theorem loaded_word {n : Nat} (small : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- One turn of the loop. The node in X7 has the header `z`. X5 has the number `x` of blocks
before, and X6 the number `c` of their votes. -/
private theorem leads_stepVote {x c : Nat} {z : BlockHeader} {rest : List BlockHeader}
    {q : Nat → Word} {heap : Memory} (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (at_ : x < period) (few : c ≤ x) (nodes : ChainAt G S (q 7) (z :: rest))
    (run : StepRun G S d b i r q m heap k) (at5 : q 5 = BitVec.ofNat 64 x)
    (at6 : q 6 = BitVec.ofNat 64 c)
    (size : readLE heap (r 2 + 40#64) 4 = BitVec.ofNat 64 period) :
    Leads G.p G.lib ⟨0x2ec844#64, q, heap⟩ fun t => t.pc = 0x2ec844#64 ∧
      StepRun G S d b i r t.regs m t.mem k ∧ t.regs 5 = BitVec.ofNat 64 (x + 1) ∧
      t.regs 6 = BitVec.ofNat 64
        (c + if (F.checker period threshold).condition z = true then 1 else 0) ∧
      t.regs 7 = readLE S.start (q 7) 8 ∧
      readLE t.mem (r 2 + 40#64) 4 = BitVec.ofNat 64 period := by
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, -, -, -, -, -, ask, -, -⟩ := call
  have lock := site.lock
  have small := window.small.1
  have shown₅ := nodes.1.shown
  have own₅ := nodes.1.own
  have voted : readLE S.start 0x5dd388#64 8 = 0x2f81c8#64 :=
    libs.votes.checker.constant.read 24 8 0x2f81c8 (by decide)
  have slots : Shown G.p.readable 8 (0x5dd370#64, 88) := libs.votes.checker.shown
  have slots' : Within S.I (0x5dd370#64, 88) := libs.votes.checker.constant.own
  have shown := ask.shown
  clear libs bulk logs debug
  step_open run
  go_run
  rw [height_signed (by omega), height_signed (by omega), ite_eq_right
    ((count_le (by omega) (by omega)).not.mpr (by omega))]
  go_run
  go_call leads_signals (period := period) (threshold := threshold) votes (fork := fork)
    (node := nodes.1) with q₁ heap ⟨answer, fine⟩
  · exact ask.same (by region)
  replace ask := ask.same (m' := heap) (by region)
  replace free := free_same (m' := heap) free (by region)
  replace size : readLE heap (r 2 + 40#64) 4 = BitVec.ofNat 64 period :=
    (Same.read (r := (r 2 + 40#64, 4)) (by region) .refl).trans size
  by_cases vote : (F.checker period threshold).condition z = true
  · rw [ite_eq_left vote] at answer ⊢
    go_run 836
    refine .done ⟨rfl, ?_, ?_, ?_, ?_, size⟩ <;> dsimp only
    · step_close
    · simp only [↓readPut]
      rw [height_signed (by omega), BitVec.ofNat_add]
    · simp only [↓readPut]
      rw [loaded_word (by omega), BitVec.ofNat_add]
    · simp only [↓readPut]
  · rw [ite_eq_right vote] at answer ⊢
    go_run 836
    refine .done ⟨rfl, ?_, ?_, ?_, ?_, size⟩ <;> dsimp only
    · step_close
    · simp only [↓readPut]
      rw [height_signed (by omega), BitVec.ofNat_add]
    · simp only [↓readPut]
      exact loaded_word (by omega)
    · simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The loop has `j` blocks left. The node in X7 is the last one of them. X5 has the number of
blocks before, and X6 the number of their votes. -/
theorem leads_stepCount (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (next : ∀ q heap c, StepRun G S d b i r q m heap k → c ≤ period →
      c = (F.checker period threshold).signalCount (h :: y :: l) →
      readLE heap (r 2 + 18446744073709551584#64) 4 = BitVec.ofNat 64 c →
      Leads G.p G.lib ⟨0x2ec88e#64, q, heap⟩ post) :
    ∀ (j x c : Nat) (rest : List BlockHeader) (q : Nat → Word) (heap : Memory),
      x + j = period → ChainAt G S (q 7) rest → j ≤ rest.length → c ≤ x →
      c + (rest.take j).countP (F.checker period threshold).condition =
        (F.checker period threshold).signalCount (h :: y :: l) →
      StepRun G S d b i r q m heap k → q 5 = BitVec.ofNat 64 x → q 6 = BitVec.ofNat 64 c →
      readLE heap (r 2 + 40#64) 4 = BitVec.ofNat 64 period →
      Leads G.p G.lib ⟨0x2ec844#64, q, heap⟩ post := by
  intro j
  induction j with
  | zero =>
    intro x c rest q heap at_ nodes enough few total run at5 at6 size
    have small := call.window.small.1
    step_open run
    go_run
    rw [height_signed (by omega), height_signed (by omega), ite_eq_left
      ((count_le (by omega) (by omega)).mpr (by omega))]
    rw [List.take_zero, List.countP_nil, Nat.add_zero] at total
    refine next _ _ c ?_ (by omega) total ?_
    · step_close
    · simp only [readMemory]
      exact stored_word (by omega)
  | succ j ih =>
    intro x c rest q heap at_ nodes enough few total run at5 at6 size
    cases rest with
    | nil => simp at enough
    | cons z rest =>
    refine (leads_stepVote libs call ready spill (by omega) few nodes run at5 at6 size).bind
      fun ⟨pc, q, heap⟩ ⟨at_, run, at5, at6, at7, size⟩ => ?_
    dsimp only at at_ run at5 at6 at7 size
    subst at_
    refine ih _ _ rest q heap (by omega) (by rw [at7]; exact nodes.2.1) (by simpa using enough)
      ?_ ?_ run at5 at6 size
    · split <;> omega
    · rw [← total, List.take_succ_cons, List.countP_cons]
      omega

end BtcLean.Impl.ISA.RV64.Chain
