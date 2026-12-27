import BtcLean.Impl.ISA.BlockRules.BlockStructure
import BtcLean.Impl.ISA.BlockRules.BodyContext
import BtcLean.Impl.ISA.RV64.Chain.BlockContextOutcome
import BtcLean.Impl.ISA.RV64.Chain.ContextVerdict
import BtcLean.Impl.ISA.RV64.Chain.PowVerdict
import BtcLean.Impl.ISA.RV64.Chain.SanityVerdict

/-!
  # The two checks of btcd decide the structure of a block

  btcd calls checkBlockSanity and checkBlockContext before it looks at a coin.
  Together they decide the rules `BlockStructure` of the consensus model, with
  two differences:

  * btcd refuses a block that has a transaction id twice. Core looks for equal
    neighbours in the merkle tree. If the ids are distinct, then Core only
    refuses the block when it shows a collision of SHA-256.
  * Before SegWit is active, btcd does not look for witness data here. Therefore
    the theorems assume that such a block has none.

  Checked claims:
  * `blockPasses_iff`: without a collision in the merkle tree, a block passes
    both checks exactly when it has the structure and distinct ids.
  * `BlockPasses.structure`: a block that passes has the structure, or it shows
    a collision.
  * `BlockPasses.of_connects`: a block that connects passes, if it creates no
    outpoint that is unspent already and shows no collision.
  * `BlockPasses.of_answers`: two answers nil mean that the block passes.
  * `BlockPasses.answers`: a block that passes gets the answer nil from both
    functions, if its time is not in the future and there are no checkpoints.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

/-- The rules that the two functions check. -/
structure BlockPasses (pow : PowParams) (params : ChainParams) (s : ChainState)
    (b : BtcLean.Block) : Prop where
  /-- The proof of work is right. -/
  work : powVerdict pow.powLimit b.header true = none
  /-- The body is right. -/
  body : BodyChecked b
  /-- The header fits to the headers before it. -/
  header : ruleCode (headerParams pow params) false (.onTop s.headers b.header) = none
  /-- The body fits to the height. -/
  context : BodyContext b s.height (lockTimeCutoff params s.height s.headers b.header)
    params.bip34Height params.scriptFlags.segwitHeight

variable {pow : PowParams} {params : ChainParams} {s : ChainState} {b : BtcLean.Block}

/-- Without witness data, the size limit is the weight limit. -/
private theorem weight_plain (length : b.LengthWithinLimits)
    (plain : ∀ tx ∈ b.txs.val, tx.isSegWit = false) : b.WeightWithinLimit := by
  have same : b.size = b.strippedSize := by
    rw [block_size, block_strippedSize]
    congr 2
    refine List.map_congr_left fun tx mem => ?_
    rw [size_eq_sum, carries_iff, plain tx mem]
    rfl
  have := length.2.2
  unfold Block.WeightWithinLimit Block.weight
  unfold Consensus.witnessScaleFactor at this
  omega

/-- The header rule has these parts. -/
private theorem header_iff (limit : pow.powLimit < 2 ^ 256)
    (link : s.headers.head?.map BlockHeader.hash = some b.header.prevBlockHash) :
    (headerParams pow params).headerRule.Holds (s.headers, b.header) ↔
      powVerdict pow.powLimit b.header true = none ∧
        ruleCode (headerParams pow params) false (.onTop s.headers b.header) = none := by
  rw [powVerdict_eq_none_iff limit, pow.checkProofOfWork_iff, ruleCode_eq_none_iff_rules]
  simp only [HeaderChainParams.headerRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  have linked : HeaderChainParams.linkRule.Holds (s.headers, b.header) := link
  exact ⟨fun rule => rule.2, fun rule => ⟨linked, rule⟩⟩

/-- A block that passes has the structure, or its merkle tree shows a collision. -/
theorem BlockPasses.structure (h : BlockPasses pow params s b)
    (limit : pow.powLimit < 2 ^ 256)
    (link : s.headers.head?.map BlockHeader.hash = some b.header.prevBlockHash)
    (plain : s.height < params.scriptFlags.segwitHeight →
      ∀ tx ∈ b.txs.val, tx.isSegWit = false) :
    BlockStructure pow params s b ∨ TreeCollides (b.txs.val.map Tx.txid) := by
  refine h.body.merkleChecked.imp_left fun merkle => ?_
  obtain ⟨final, coinbase, late⟩ := (bodyContext_iff params s.height s.headers b).mp h.context
  have both : b.WitnessMalleationChecked params.scriptFlags.segwitHeight s.height ∧
      b.WeightWithinLimit := by
    rcases lt_or_ge s.height params.scriptFlags.segwitHeight with early | at_
    · exact ⟨(b.witnessMalleationChecked_of_lt early).mpr (plain early),
        weight_plain h.body.length (plain early)⟩
    · exact late at_
  exact ⟨(header_iff limit link).mpr ⟨h.work, h.header⟩,
    ((blockStatelessRule _).check_iff _).mp ((blockStatelessRule_check_iff _ _ b).mpr
      ⟨merkle, h.body.length, h.body.first, h.body.later, h.body.each, h.body.sigOps, both⟩),
    coinbase, final⟩

/-- A block with the structure and with distinct ids passes. -/
theorem BlockPasses.of_structure (h : BlockStructure pow params s b)
    (limit : pow.powLimit < 2 ^ 256) (unique : (b.txs.val.map Tx.txid).Nodup) :
    BlockPasses pow params s b := by
  obtain ⟨merkle, one, two, three, four, five, witness, weight⟩ :=
    (blockStatelessRule_check_iff _ _ b).mp (((blockStatelessRule _).check_iff _).mpr h.stateless)
  have link : HeaderChainParams.linkRule.Holds (s.headers, b.header) := h.header _ (.head _)
  have header := (header_iff limit link).mp h.header
  exact ⟨header.1, ⟨one, two, three, four, ((Block.merkleChecked_iff b).mp merkle).1, unique, five⟩,
    header.2, (bodyContext_iff params s.height s.headers b).mpr
      ⟨h.finality, h.coinbaseHeight, fun _ => ⟨witness, weight⟩⟩⟩

/-- A block that connects passes. -/
theorem BlockPasses.of_connects (h : BlockConnects pow params s b)
    (limit : pow.powLimit < 2 ^ 256) (new : CreatesNoUnspent s.utxos b.txs.val)
    (hard : NoTxidCollision b.txs.val) : BlockPasses pow params s b :=
  .of_structure (.of_connects h) limit (connects_nodup h new hard)

/-- Without a collision in the merkle tree, a block passes exactly when it has the
structure and distinct ids. -/
theorem blockPasses_iff (limit : pow.powLimit < 2 ^ 256)
    (link : s.headers.head?.map BlockHeader.hash = some b.header.prevBlockHash)
    (plain : s.height < params.scriptFlags.segwitHeight → ∀ tx ∈ b.txs.val, tx.isSegWit = false)
    (hard : ¬TreeCollides (b.txs.val.map Tx.txid)) :
    BlockPasses pow params s b ↔
      BlockStructure pow params s b ∧ (b.txs.val.map Tx.txid).Nodup :=
  ⟨fun h => ⟨(h.structure limit link plain).resolve_right hard, h.body.unique⟩,
    fun h => .of_structure h.1 limit h.2⟩

variable {times : Nat → Prop} {error : Option Nat} {first second : Word} {good : Bool}
  {last : Option Nat → Prop} {kept : Prop}

/-- Two answers nil mean that the block passes. -/
theorem BlockPasses.of_answers
    (sanity : SanityVerdict pow.powLimit b.header true times error)
    (one : Verdict (error = none ∧ BodyChecked b) first) (nil : first = 0#64)
    (two : BlockContextOutcome (ContextVerdict (headerParams pow params) false false
      (.onTop s.headers b.header) good last) false (BodyContext b s.height
        (lockTimeCutoff params s.height s.headers b.header) params.bip34Height
        params.scriptFlags.segwitHeight) kept second) (nil' : second = 0#64) :
    BlockPasses pow params s b := by
  have table : (0#64 : Word) ≠ ruleErrorTable := by decide
  have fine : error = none ∧ BodyChecked b := by
    by_contra no
    exact table (nil.symm.trans (one.2 no))
  have work : powVerdict pow.powLimit b.header true = none := by
    obtain ⟨none, -⟩ := fine
    cases sanity with
    | pow c bad => cases none
    | time now fine shown => exact fine
  have known : ContextVerdict (headerParams pow params) false false
      (.onTop s.headers b.header) good last none → ruleCode (headerParams pow params) false
        (.onTop s.headers b.header) = none := fun h =>
    ruleCode_eq_none_iff_rules.mpr (contextVerdict_iff.mp h).1
  cases two with
  | header code bad eq => exact absurd (nil'.symm.trans eq) table
  | skip fine quick nil => cases quick
  | pass ok slow holds new nil => exact ⟨work, fine.2, known ok, holds⟩
  | fail ok slow breaks eq => exact absurd (nil'.symm.trans eq) table

/-- A block that passes gets the answer nil twice, if it does not come from the future and
there are no checkpoints. -/
theorem BlockPasses.answers (h : BlockPasses pow params s b)
    (sanity : SanityVerdict pow.powLimit b.header true times error)
    (one : Verdict (error = none ∧ BodyChecked b) first)
    (two : BlockContextOutcome (ContextVerdict (headerParams pow params) false false
      (.onTop s.headers b.header) true (· = none)) false (BodyContext b s.height
        (lockTimeCutoff params s.height s.headers b.header) params.bip34Height
        params.scriptFlags.segwitHeight) kept second)
    (soon : ∀ now, times now → futureTimeRule.Holds (now, b.header)) :
    first = 0#64 ∧ second = 0#64 := by
  constructor
  · refine one.1 ⟨?_, h.body⟩
    cases sanity with
    | pow c bad => rw [h.work] at bad; cases bad
    | time now fine shown =>
      exact ite_eq_right ((futureTimeRule_holds_iff _ _).mp (soon now shown))
  · cases two with
    | header code bad eq =>
      generalize same : some code = e at bad
      cases bad with
      | rule c bad => rw [h.header] at bad; cases bad
      | skip _ _ => cases same
      | mismatch _ _ bad => cases bad
      | fork c _ _ _ reached => subst reached; simp at same
    | skip fine quick nil => exact nil
    | pass fine slow holds new nil => exact nil
    | fail fine slow breaks eq => exact absurd h.context breaks

end BtcLean.Impl.ISA.RV64.Chain
