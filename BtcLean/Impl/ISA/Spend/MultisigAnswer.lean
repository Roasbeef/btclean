import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Script.Spend.MultisigScript

/-!
  # The CHECKMULTISIG answer for an arbitrary script code

  OP_CHECKMULTISIG asks one question about a list of signatures, a list of
  keys and one extra item. As for CHECKSIG, the locking template only chooses
  the script code. This module states the question once for base and witness
  v0, with up to 20 keys and any number encoding of the two counts.

  The walk starts from the last signature and the last key. DERSIG inspects a
  signature only when the walk reaches it. A walk that runs out of keys is
  false without looking at the remaining signatures. The extra item is tested
  after the walk.

  Checked claims:
  * `OP_CHECKMULTISIG` replaces its operands with the answer or stops with
    the answer's error, for any other items below them.
  * The walk is true exactly if DERSIG admits every signature and the
    signatures verify in order against a sublist of the keys.
  * The answer is true exactly if the walk is and NULLDUMMY admits the
    extra item.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {ctx : SpendContext} {version : SigVersion}
  {code dummy : List UInt8} {sigs keys : List (List UInt8)}

/-- The walk over signatures and keys, both listed in script order, for a
script whose bytes after the last executed OP_CODESEPARATOR are `code`. -/
def multisigWalk (flags : Flags) (ctx : SpendContext) (version : SigVersion)
    (code : List UInt8) (sigs keys : List (List UInt8)) : Except ScriptError Bool :=
  matchSignatures ⟨flags, version, ctx.signatureChecker none none, code⟩
    (multisigScriptCode version code sigs) sigs.reverse keys.reverse

/-- One OP_CHECKMULTISIG. The walk runs first and can stop with SIG_DER. Then
NULLDUMMY requires the extra item below the signatures to be empty. -/
def multisigAnswer (flags : Flags) (ctx : SpendContext) (version : SigVersion)
    (code dummy : List UInt8) (sigs keys : List (List UInt8)) : Except ScriptError Bool :=
  (multisigWalk flags ctx version code sigs keys).bind fun ok =>
    if flags.nullDummy && !dummy.isEmpty then .error .sigNullDummy else .ok ok

/-- The answer is true exactly if the walk is true and the extra item is
empty or NULLDUMMY is inactive. -/
theorem passes_multisigAnswer :
    passes (multisigAnswer flags ctx version code dummy sigs keys) =
      (passes (multisigWalk flags ctx version code sigs keys) &&
        (!flags.nullDummy || dummy.isEmpty)) := by
  unfold multisigAnswer
  rcases multisigWalk flags ctx version code sigs keys with _ | _ | _ <;>
    cases flags.nullDummy <;> cases dummy <;> rfl

/-! ## The walk -/

/-- The walk does not read the script stored in its context. -/
theorem matchSignatures_script (c : Context) (script code : List UInt8)
    (sigs keys : List (List UInt8)) :
    matchSignatures c code sigs keys = matchSignatures { c with script } code sigs keys := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> rfl
  | cons key keys ih =>
    cases sigs with
    | nil => rfl
    | cons sig sigs => simp only [matchSignatures, ih]

/-- A true walk admits the encoding of every signature and matches the
signatures in order with a sublist of the keys. -/
theorem matchSignatures_true {c : Context} {code : List UInt8} {sigs keys : List (List UInt8)}
    (walk : matchSignatures c code sigs keys = .ok true) :
    (∀ sig ∈ sigs, checkSignatureEncoding c.flags sig = .ok ()) ∧
      ∃ chosen : List (List UInt8), chosen.Sublist keys ∧
        List.Forall₂ (fun sig key => c.checker.checkEcdsa sig key code c.sigVersion = true)
          sigs chosen := by
  induction keys generalizing sigs with
  | nil =>
    cases sigs with
    | nil => exact ⟨by simp, [], .slnil, .nil⟩
    | cons sig sigs => cases walk
  | cons key keys ih =>
    cases sigs with
    | nil => exact ⟨by simp, [], List.nil_sublist _, .nil⟩
    | cons sig sigs =>
      simp only [matchSignatures, bind, Except.bind] at walk
      split at walk
      · cases walk
      rename_i admitted
      split_ifs at walk with found
      · cases walk
      · obtain ⟨valid, chosen, sub, rel⟩ := ih walk
        exact ⟨List.forall_mem_cons.mpr ⟨admitted, valid⟩, key :: chosen, sub.cons_cons key,
          .cons found rel⟩
      · cases walk
      obtain ⟨valid, chosen, sub, rel⟩ := ih walk
      exact ⟨valid, chosen, sub.cons key, rel⟩

/-- The walk is true exactly if DERSIG admits every signature and the
signatures verify in script order against some of the keys in script
order. -/
theorem multisigWalk_iff :
    multisigWalk flags ctx version code sigs keys = .ok true ↔
      (∀ sig ∈ sigs, checkSignatureEncoding flags sig = .ok ()) ∧
        ∃ chosen : List (List UInt8), chosen.Sublist keys ∧
          List.Forall₂ (fun sig key => ctx.checkEcdsa sig key
            (multisigScriptCode version code sigs) version = true) sigs chosen := by
  constructor
  · intro walk
    obtain ⟨valid, chosen, sub, rel⟩ := matchSignatures_true walk
    refine ⟨fun sig mem => valid sig (List.mem_reverse.mpr mem), chosen.reverse,
      List.reverse_sublist.mp (by simpa using sub), ?_⟩
    apply List.forall₂_reverse_iff.mp
    rw [List.reverse_reverse]
    exact rel
  rintro ⟨valid, chosen, sub, rel⟩
  exact matchSignatures_of_sublist _ _ (fun sig mem => valid sig (List.mem_reverse.mp mem))
    sub.reverse (List.forall₂_reverse_iff.mpr rel)

/-- The answer passes exactly if DERSIG admits every signature, the
signatures verify in order against some of the keys, and NULLDUMMY admits the
extra item. -/
theorem passes_multisigAnswer_iff :
    passes (multisigAnswer flags ctx version code dummy sigs keys) = true ↔
      (∀ sig ∈ sigs, checkSignatureEncoding flags sig = .ok ()) ∧
        (∃ chosen : List (List UInt8), chosen.Sublist keys ∧
          List.Forall₂ (fun sig key => ctx.checkEcdsa sig key
            (multisigScriptCode version code sigs) version = true) sigs chosen) ∧
        (flags.nullDummy = true → dummy = []) := by
  have walk : passes (multisigWalk flags ctx version code sigs keys) = true ↔
      multisigWalk flags ctx version code sigs keys = .ok true := by
    rcases multisigWalk flags ctx version code sigs keys with _ | _ | _ <;> simp [passes]
  rw [passes_multisigAnswer, Bool.and_eq_true, walk, multisigWalk_iff, and_assoc]
  simp [Bool.or_eq_true, imp_iff_not_or]

/-! ## The opcode -/

/-- OP_CHECKMULTISIG pops the key count, the keys, the signature count, the
signatures and one extra item. It pushes the answer for the current script
code and counts the keys as opcodes. The counts may use any encoding that
reads as the right number. -/
theorem checkMultiSig_answer (c : Context) (s : ExecState) {total required : List UInt8}
    {rest : List (List UInt8)}
    (checker : c.checker = ctx.signatureChecker none none) (ecdsa : c.sigVersion ≠ .tapscript)
    (stack : s.stack = total :: (keys.reverse ++ required :: (sigs.reverse ++ dummy :: rest)))
    (readTotal : readNumber total = .ok keys.length)
    (readRequired : readNumber required = .ok sigs.length)
    (enough : sigs.length ≤ keys.length) (limit : keys.length ≤ 20)
    (count : s.opCount + keys.length ≤ 201) :
    checkMultiSig c false s =
      (multisigAnswer c.flags ctx c.sigVersion (scriptCode c s) dummy sigs keys).map
        fun ok => { s with
          stack := encodeBool ok :: rest
          opCount := s.opCount + keys.length } := by
  have at1 : (total :: (keys.reverse ++ required :: (sigs.reverse ++ dummy :: rest)))[
      keys.length + 1]? = some required := by simp
  have at2 : (total :: (keys.reverse ++ required :: (sigs.reverse ++ dummy :: rest)))[
      keys.length + sigs.length + 2]? = some dummy := by
    rw [show keys.length + sigs.length + 2 = (keys.length + (sigs.length + 1)) + 1 by omega]
    simp
  have takeKeys : ((total :: (keys.reverse ++ required :: (sigs.reverse ++ dummy :: rest))).drop
      1).take keys.length = keys.reverse := by simp
  have takeSigs : ((total :: (keys.reverse ++ required :: (sigs.reverse ++ dummy :: rest))).drop
      (keys.length + 2)).take sigs.length = sigs.reverse := by
    rw [show keys.length + 2 = (keys.length + 1) + 1 by omega, List.drop_succ_cons]
    simp [List.drop_append, List.drop_eq_nil_of_le]
  have after : (total :: (keys.reverse ++ required :: (sigs.reverse ++ dummy :: rest))).drop
      (keys.length + sigs.length + 3) = rest := by
    rw [show keys.length + sigs.length + 3 = (keys.length + sigs.length + 2) + 1 by omega,
      List.drop_succ_cons]
    simp [List.drop_append, List.drop_eq_nil_of_le,
      show keys.length + sigs.length + 2 - keys.length = (sigs.length + 1) + 1 by omega]
    omega
  have same : ∀ items ops, scriptCode c { s with stack := items, opCount := ops } =
      scriptCode c s := fun _ _ => rfl
  have mode : (c.sigVersion = .tapscript) = False := by simp [ecdsa]
  have walk : matchSignatures c (if c.sigVersion = .base then
      sigs.reverse.foldl (fun code sig => findAndDelete code (pushEncoding sig)) (scriptCode c s)
      else scriptCode c s) sigs.reverse keys.reverse =
      multisigWalk c.flags ctx c.sigVersion (scriptCode c s) sigs keys := by
    rw [matchSignatures_script c (scriptCode c s), checker]
    rfl
  unfold checkMultiSig multisigAnswer
  rw [stack]
  simp only [mode, ite_false, readTotal, bind, Except.bind,
    show ¬ ((keys.length : Int) < 0 ∨ 20 < (keys.length : Int)) by omega, Int.toNat_natCast,
    show ¬ 201 < s.opCount + keys.length by omega, at1, readRequired,
    show ¬ ((sigs.length : Int) < 0 ∨ (keys.length : Int) < sigs.length) by omega, at2, takeKeys,
    takeSigs, same, walk, after]
  rcases multisigWalk c.flags ctx c.sigVersion (scriptCode c s) sigs keys with _ | ok
  · rfl
  cases c.flags.nullDummy <;> cases dummy <;> rfl

end BtcLean.Impl.ISA.Spend
