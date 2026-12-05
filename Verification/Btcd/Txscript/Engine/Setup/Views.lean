import Txscript.Engine.Setup.Extras

/-!
  # The four views of the concrete extras

  The opcode-handler theorems are stated over interfaces of an abstract
  `ExtrasRep`: `LockTimeRep` (`Push/LockTime.lean`), `SigRep`
  (`Sig/SigRep.lean`), `HashCacheRep` (`Sig/Go/HashCacheRep.lean`) and
  `TapSigRep` (`Sig/Go/TapscriptRep.lean`). This module instantiates each of
  them for the concrete extras `extrasRep sc` (`Setup/Extras.lean`), for
  every spend and every way `NewEngine` leaves the previous outputs and the
  hash cache.

  * `lockTimeRep sc`.
  * `sigRep sc`: the previous-output entries are the state's
    (`ExtrasState.prevOutEntries`), whatever their resolution; the signature
    calls are `sigOpsOf sc st`, the Lean instantiation for the spend.
  * `stepLink_of_checker`: the step link the signature handler triples take
    (`SigRep.StepLink`) holds of the concrete extras for every step, from
    the link on every query (`sigLink_ofSpend`), given the tapleaf hash the
    extras record with a taproot context (`leaf_of_own`).
  * `hashCacheRep sc`: over `sigRep sc`.
  * `tapSigRep sc`: over `sigRep sc`; with a taproot context the extras
    record that some input counts as spending a version 1 output.

  The previous-output entries a handler path reads are preconditions of the
  handler theorems; `prevOutEntries_eq_allPrevOuts` and
  `prevOutEntry_of_resolved` (`Setup/Extras.lean`) derive them from the
  agreement fact the extras record.

  Checked claims:
  * `lockTimeRep`, `sigRep`, `hashCacheRep`, `tapSigRep`: the four
    interfaces hold of the concrete extras (each is a definition whose
    fields are proofs).
  * `lockLink_of_checker`, `sigViewOps_of_checker`: the link and view
    fields.
  * `stepLink_of_checker`: the signature calls of the concrete extras answer
    the represented checker on the queries of every opcode in every state.
  * `leaf_of_own`: with a taproot context the extras carry a tapleaf hash.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (Context ExecState Opcode SignatureChecker SpendContext)

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable {pc : IProp GF}
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- The lock-time view of an extras state is its lock-time component, and the
represented checker runs Core's lock-time rules on it. -/
theorem lockLink_of_checker (sc : SpendContext) (st : ExtrasState) (c : SignatureChecker)
    (h : extrasChecker sc st c) : LockTimeLink st.lock c := by
  obtain ⟨rfl, -, -, -, -, -, hlt, hver, ⟨inp, hinp, hseq⟩, -⟩ := h
  exact ⟨sc, inp, hinp, hseq, hlt.symm, hver.symm, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **`LockTimeRep` of the concrete extras**, for every spend. -/
noncomputable def lockTimeRep (sc : SpendContext) : LockTimeRep (extrasRep GF sc pc) where
  view st := st.lock
  view_own vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗ _
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, #Hs, #Hl, -⟩
    iframe H Hl
  view_checker st c h := lockLink_of_checker sc st c h

/-- The signature calls of the concrete extras: the Lean instantiation for
the spend, the state's annex and the state's tapleaf hash (`0` when there is
none). -/
def sigOpsOf (sc : SpendContext) (st : ExtrasState) : Sig.SigOps :=
  Sig.SigOps.ofSpend sc st.annex (st.leaf.getD 0)

/-- The signature calls of an extras state are the Lean instantiation for the
spend it represents, given that with a taproot context the state carries a
tapleaf hash. -/
theorem sigViewOps_of_checker (sc : SpendContext) (m : EngineMode) (st : ExtrasState)
    (c : SignatureChecker) (h : extrasChecker sc st c)
    (hm : m.taprootCtx ≠ null → st.leaf.isSome) :
    SigViewOps st.sig m sc.tx sc.spentOutputs (sigOpsOf sc st) := by
  obtain ⟨-, hidx, hlen, htxIdx, -, hamt, -, -, -, hleaf⟩ := h
  refine ⟨sc, st.annex, st.leaf.getD 0, rfl, rfl, rfl, hlen, htxIdx, hidx, hamt, fun ht => ?_⟩
  obtain ⟨leaf, hl⟩ := Option.isSome_iff_exists.mp (hm ht)
  rw [hl]
  exact hleaf leaf hl

/-- With a taproot context, a concrete extras state carries a tapleaf hash:
the extras record it without being consumed. -/
theorem leaf_of_own (sc : SpendContext) (vm : Loc) (m : EngineMode) (st : ExtrasState) :
    ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗ ⌜m.taprootCtx ≠ null → st.leaf.isSome⌝ := by
  iintro H
  icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, -, -, %Hf⟩
  iframe H
  ipureintro
  exact fun ht => (Hf.2 ht).1

/-- **`SigRep` of the concrete extras**: the represented transaction and
spent outputs are the spend's, the previous-output entries the state's. -/
noncomputable def sigRep (sc : SpendContext) : SigRep (extrasRep GF sc pc) where
  view st := st.sig
  view_own vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗ _
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, #Hs, -⟩
    iframe H Hs
  scripts_open vm m st := by
    change ownExtras GF sc vm m st ⊢ engineField go!"scripts" vm ↦ st.sig.scripts ∗
      (engineField go!"scripts" vm ↦ st.sig.scripts -∗ ownExtras GF sc vm m st)
    unfold ownExtras
    iintro ⟨Hs, Hscr, Hl, Htx, Hpo, Hhc, Htap, Hrest, %Hf⟩
    iframe Hscr
    iintro Hscr
    iframe
    ipureintro; exact Hf
  tx _ := sc.tx
  spentOutputs _ := sc.spentOutputs
  prevOutEntries st := st.prevOutEntries
  view_tx vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      TxscriptSighash.ownMsgTx _ sc.tx ∗
      TxscriptSighash.ownPrevOuts st.sig.prevOuts st.prevOutEntries
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, #Htx, #Hpo, -⟩
    iframe H Htx Hpo
  ops st := sigOpsOf sc st
  view_ops vm m st c h := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      ⌜SigViewOps st.sig m sc.tx sc.spentOutputs (sigOpsOf sc st)⌝
    iintro H
    icases leaf_of_own sc vm m st $$ H with ⟨H, %Hl⟩
    iframe H
    ipureintro
    exact sigViewOps_of_checker sc m st c h Hl
  view_agree vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗ ⌜PrevOutsAgree st.prevOutEntries
      sc.spentOutputs⌝
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, -, -, %Hf⟩
    iframe H
    ipureintro
    exact Hf.1

/-- **The step link of the concrete extras.** For a context whose checker the
extras state represents and whose signature version is the mode's, given
that with a taproot context the state carries a tapleaf hash, the extras'
signature calls answer the checker on the queries of every opcode in every
state. It is derived from the link on every query, `sigLink_ofSpend`. -/
theorem stepLink_of_checker (sc : SpendContext) (m : EngineMode) (st : ExtrasState)
    (ctx : Context) (h : extrasChecker sc st ctx.checker)
    (hv : ctx.sigVersion = m.sigVersion) (hm : m.taprootCtx ≠ null → st.leaf.isSome)
    (op : Opcode) (s : ExecState) : (sigRep (GF := GF) (pc := pc) sc).StepLink st ctx op s := by
  change Sig.SigLinkOn (sigOpsOf sc st) ctx.checker ctx.sigVersion
    (_root_.BtcLean.Script.Interpreter.executeQueries ctx op s)
  rw [h.1]
  unfold sigOpsOf
  by_cases ht : m.taprootCtx = null
  · exact (Sig.sigLink_ofSpend_of_ne_tapscript sc st.annex st.annex _ st.leaf ctx.sigVersion
      (fun h => (EngineMode.sigVersion_eq_tapscript_iff m).mp (hv ▸ h) ht)).on _
  · obtain ⟨leaf, hl⟩ := Option.isSome_iff_exists.mp (hm ht)
    rw [hl]
    exact (Sig.sigLink_ofSpend sc st.annex leaf ctx.sigVersion).on _

/-- **`HashCacheRep` of the concrete extras**: the hash cache is `nil` or the
one `newTxSigHashes` builds for the spend. -/
theorem hashCacheRep (sc : SpendContext) : Sig.HashCacheRep (sigRep (GF := GF) (pc := pc) sc) where
  view_hashCache vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      Sig.ownHashCache st.sig.hashCache sc.tx sc.spentOutputs
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, #Hhc, -⟩
    iframe H Hhc

variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]

/-- **`TapSigRep` of the concrete extras**: with a taproot context, a cache
that is not `nil` is the one `newTxSigHashes` builds for the spend, and some
input of the spend counts as spending a version 1 output. -/
theorem tapSigRep (sc : SpendContext) : TapSigRep (sigRep (GF := GF) (pc := pc) sc) where
  hashCache_own vm m st htap hnn := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      TxscriptSighash.ownTxSigHashes st.sig.hashCache sc.tx sc.spentOutputs
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, #Hhc, -⟩
    change st.sig.hashCache ≠ null at hnn
    unfold Sig.ownHashCache
    simp only [hnn, ↓reduceIte]
    iframe H Hhc
  hasV1 vm m st htap := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      ⌜TxscriptSighash.hasV1Inputs sc.tx.body sc.spentOutputs = true⌝
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, -, -, %Hf⟩
    iframe H
    ipureintro
    exact (Hf.2 htap).2

end

end Setup
end TxscriptEngine
end Perennial
