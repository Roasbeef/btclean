import BtcLean.Script.Spend.EcdsaScripts

/-!
  # Running the standard multisig script

  The bare multisig script `OP_m <key_1> … <key_n> OP_n OP_CHECKMULTISIG`
  for `1 ≤ m ≤ n ≤ 16`, run symbolically in the interpreter. The
  signatures sit on the stack above Core's extra dummy element, `sig_1`
  deepest and `sig_m` on top, and `OP_CHECKMULTISIG` walks them against the
  keys from `key_1` on: each signature must verify against a key after the
  one the previous signature used. `matchSignatures_of_sublist` states that
  walk as a relation: the signatures verify one by one against a sublist of
  the keys.

  The ECDSA verdict stays abstract (any `SignatureChecker`), as in
  `EcdsaScripts`, so the lemmas serve bare, P2SH and P2WSH spends alike.
  Under the legacy signature version `OP_CHECKMULTISIG` first removes the
  push of every signature from the script code;
  `findAndDelete_multisigScript` shows that this removes nothing when no
  signature is one of the keys.

  Checked claims:
  * `matchSignatures_of_sublist`: the signature walk succeeds when every
    signature passes the encoding rule and the signatures verify in order
    against a sublist of the keys.
  * `checkMultiSig_eq_ok`: `OP_CHECKMULTISIG` on the stack
    `n keys m sigs dummy` with a successful walk leaves true.
  * `run_multisigScript`, `eval_multisigScript`: the multisig script on the
    stack `sig_m … sig_1 dummy` leaves true, given an empty dummy under
    NULLDUMMY.
  * `findAndDelete_multisigScript`, `multisigScriptCode_multisigScript`:
    removing the pushes of signatures that are not keys leaves the script
    unchanged.
  * `witnessProgram?_multisigScript`, `isPayToScriptHash_multisigScript`:
    the multisig script is neither a witness program nor P2SH.
-/

namespace BtcLean.Script

open Interpreter

/-! ## The signature walk -/

/-- The `OP_CHECKMULTISIG` walk succeeds when every signature passes the
consensus encoding rule and the signatures verify, in order, against the
keys of a sublist of the keys: one key each, in the order the keys appear. -/
theorem matchSignatures_of_sublist (ctx : Context) (code : List UInt8)
    {sigs chosen keys : List (List UInt8)}
    (henc : ∀ sig ∈ sigs, checkSignatureEncoding ctx.flags sig = .ok ())
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (fun sig key => ctx.checker.checkEcdsa sig key code ctx.sigVersion = true)
      sigs chosen) :
    matchSignatures ctx code sigs keys = .ok true := by
  induction keys generalizing sigs chosen with
  | nil =>
    rw [List.sublist_nil.mp hsub] at hrel
    rw [List.forall₂_nil_right_iff.mp hrel]
    rfl
  | cons key keys ih =>
    cases sigs with
    | nil => exact matchSignatures_nil ctx code _
    | cons sig sigs =>
      obtain ⟨c, cs, hc, hcs, rfl⟩ := List.forall₂_cons_left_iff.mp hrel
      have hlen := hcs.length_eq
      have hencs : ∀ x ∈ sigs, checkSignatureEncoding ctx.flags x = .ok () :=
        fun x hx => henc x (List.mem_cons_of_mem _ hx)
      simp only [matchSignatures, henc sig (List.mem_cons_self ..), bind, Except.bind]
      by_cases hk : ctx.checker.checkEcdsa sig key code ctx.sigVersion = true
      · have hcs' : cs.Sublist keys := by
          rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, h⟩
          · exact (List.sublist_cons_self c cs).trans h
          · cases hr; exact h
        have := hcs'.length_le
        simp only [hk, ↓reduceIte, show ¬ keys.length < sigs.length by omega]
        exact ih hencs hcs' hcs
      · have hsub' : (c :: cs).Sublist keys := by
          rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, h⟩
          · exact h
          · cases hr; exact absurd hc hk
        have := hsub'.length_le
        simp only [List.length_cons] at this
        simp only [hk, Bool.false_eq_true, ↓reduceIte,
          show ¬ keys.length < sigs.length + 1 by omega]
        exact ih henc hsub' (List.Forall₂.cons hc hcs)

/-- `OP_CHECKMULTISIG` on the stack `n key_n … key_1 m sig_m … sig_1 dummy`
(top first), with `m ≤ n ≤ 16`, an empty dummy under NULLDUMMY, and a
successful signature walk over the script code, replaces those elements with
true and adds `n` to the opcode count. -/
theorem checkMultiSig_eq_ok {ctx : Context} (hsv : ctx.sigVersion ≠ .tapscript) {s : ExecState}
    {keys sigs : List (List UInt8)} {dummy : List UInt8} {rest : List (List UInt8)}
    (hm : sigs.length ≤ keys.length) (hn : keys.length ≤ 16)
    (hstack : s.stack = ScriptNum.encode keys.length :: (keys.reverse ++
      ScriptNum.encode sigs.length :: (sigs.reverse ++ dummy :: rest)))
    (hcount : s.opCount + keys.length ≤ 201)
    (hmatch : matchSignatures ctx
      (if ctx.sigVersion = .base then
        sigs.reverse.foldl (fun code sig => findAndDelete code (pushEncoding sig))
          (scriptCode ctx s)
      else scriptCode ctx s) sigs.reverse keys.reverse = .ok true)
    (hdummy : ctx.flags.nullDummy = true → dummy = []) :
    checkMultiSig ctx false s =
      .ok { s with stack := encodeBool true :: rest, opCount := s.opCount + keys.length } := by
  have hn' : |(keys.length : Int)| < 2 ^ 31 := by
    rw [abs_of_nonneg (by omega)]; omega
  have hm' : |(sigs.length : Int)| < 2 ^ 31 := by
    rw [abs_of_nonneg (by omega)]; omega
  have hidx1 : (ScriptNum.encode keys.length :: (keys.reverse ++
      ScriptNum.encode sigs.length :: (sigs.reverse ++ dummy :: rest)))[keys.length + 1]? =
      some (ScriptNum.encode sigs.length) := by
    simp
  have hidx2 : (ScriptNum.encode keys.length :: (keys.reverse ++
      ScriptNum.encode sigs.length :: (sigs.reverse ++ dummy :: rest)))[
        keys.length + sigs.length + 2]? = some dummy := by
    rw [show keys.length + sigs.length + 2 = (keys.length + (sigs.length + 1)) + 1 by omega]
    simp
  have hkeys : ((ScriptNum.encode keys.length :: (keys.reverse ++
      ScriptNum.encode sigs.length :: (sigs.reverse ++ dummy :: rest))).drop 1).take
        keys.length = keys.reverse := by
    simp
  have hsigs : ((ScriptNum.encode keys.length :: (keys.reverse ++
      ScriptNum.encode sigs.length :: (sigs.reverse ++ dummy :: rest))).drop
        (keys.length + 2)).take sigs.length = sigs.reverse := by
    rw [show keys.length + 2 = (keys.length + 1) + 1 by omega, List.drop_succ_cons]
    simp [List.drop_append, List.drop_eq_nil_of_le]
  have hrest : (ScriptNum.encode keys.length :: (keys.reverse ++
      ScriptNum.encode sigs.length :: (sigs.reverse ++ dummy :: rest))).drop
        (keys.length + sigs.length + 3) = rest := by
    rw [show keys.length + sigs.length + 3 = (keys.length + sigs.length + 2) + 1 by omega,
      List.drop_succ_cons]
    simp [List.drop_append, List.drop_eq_nil_of_le,
      show keys.length + sigs.length + 2 - keys.length = (sigs.length + 1) + 1 by omega]
    omega
  have hcode : ∀ st oc, scriptCode ctx { s with stack := st, opCount := oc } =
      scriptCode ctx s := fun _ _ => rfl
  unfold checkMultiSig
  rw [hstack]
  have hsv' : (ctx.sigVersion = .tapscript) = False := by simp [hsv]
  simp only [hsv', ite_false, readNumber_encode hn', bind, Except.bind,
    show ¬ ((keys.length : Int) < 0 ∨ 20 < (keys.length : Int)) by omega, Int.toNat_natCast,
    show ¬ 201 < s.opCount + keys.length by omega, hidx1, readNumber_encode hm',
    show ¬ ((sigs.length : Int) < 0 ∨ (keys.length : Int) < sigs.length) by omega, hidx2, hkeys,
    hsigs, hcode, hmatch, hrest]
  cases hnd : ctx.flags.nullDummy
  · rfl
  · simp [hdummy hnd]

/-- In an executing branch with room on the stack, a small-number opcode
`OP_1 … OP_16` pushes its number and moves to the next opcode position. -/
theorem step_smallNumber {ctx : Context} {op : UInt8} (hlo : 0x51 ≤ op.toNat)
    (hhi : op.toNat ≤ 0x60) {n : Nat} {s : ExecState} (hexec : s.conditions = [])
    (hroom : s.stack.length + s.altStack.length < 1000) :
    step ctx ⟨op, []⟩ n s = .ok { s with
      stack := ScriptNum.encode ((op.toNat : Int) - 0x50) :: s.stack,
      opcodePosition := s.opcodePosition + 1 } := by
  have hfit : ¬ 1000 < s.stack.length + 1 + s.altStack.length := by omega
  simp [step, dispatch, countOpcode, show ¬ 0x60 < op.toNat by omega,
    Opcode.ofByte_of_smallNumber hlo hhi, Opcode.isDisabled, hexec, execute, push, bind,
    Except.bind, checkStackSize, hfit]


/-! ## The script -/

/-- The `OP_m <key_1> … <key_n> OP_n OP_CHECKMULTISIG` script, for `m` and
`n` from 1 to 16. -/
def multisigScript (m : Nat) (keys : List (List UInt8)) : List UInt8 :=
  UInt8.ofNat (0x50 + m) :: (keys.flatMap pushEncoding ++ [UInt8.ofNat (0x50 + keys.length), 0xae])

/-- Running the multisig script for `1 ≤ m ≤ n ≤ 16` keys of at most 75
bytes from a state with no open conditional, an empty altstack, no opcode
counted and the stack `sig_m … sig_1 dummy` (top first) above at most 900
more elements, with an empty dummy under NULLDUMMY and a successful signature
walk over the script code, ends with true on top of the other elements. -/
theorem run_multisigScript {ctx : Context} (hpre : ctx.sigVersion.isPreTapscript = true)
    (hsv : ctx.sigVersion ≠ .tapscript) {keys sigs : List (List UInt8)} {dummy : List UInt8}
    {rest : List (List UInt8)} {s : ExecState}
    (hm0 : 1 ≤ sigs.length) (hm : sigs.length ≤ keys.length) (hn : keys.length ≤ 16)
    (hkeys : ∀ key ∈ keys, key.length ≤ 75) (hroom : rest.length ≤ 900)
    (hstack : s.stack = sigs.reverse ++ dummy :: rest) (hexec : s.conditions = [])
    (halt : s.altStack = []) (hcount : s.opCount = 0)
    (hdummy : ctx.flags.nullDummy = true → dummy = [])
    (hmatch : matchSignatures ctx
      (if ctx.sigVersion = .base then
        sigs.reverse.foldl (fun code sig => findAndDelete code (pushEncoding sig))
          (scriptCode ctx s)
      else scriptCode ctx s) sigs.reverse keys.reverse = .ok true) :
    ∃ s', run ctx (multisigScript sigs.length keys) s = .ok s' ∧ s'.stack = [1] :: rest := by
  have hmOp : (UInt8.ofNat (0x50 + sigs.length)).toNat = 0x50 + sigs.length := by
    simp; omega
  have hnOp : (UInt8.ofNat (0x50 + keys.length)).toNat = 0x50 + keys.length := by
    simp; omega
  have hlen : (sigs.reverse ++ dummy :: rest).length = sigs.length + 1 + rest.length := by
    simp; omega
  unfold multisigScript
  rw [run_opcode (by omega) (by intro h; rw [h] at hmOp; simp at hmOp; omega),
    step_smallNumber (by omega) (by omega) hexec (by rw [hstack, halt, hlen]; simp; omega)]
  dsimp only
  rw [run_pushes_append keys (fun k h => (hkeys k h).trans (by decide)) ?c1 ?c2]
  case c1 => exact hexec
  case c2 => simp [hstack, halt, hlen]; omega
  rw [run_opcode (by omega) (by intro h; rw [h] at hnOp; simp at hnOp; omega),
    step_smallNumber (by omega) (by omega) ?c3 ?c4]
  case c3 => exact hexec
  case c4 => simp [hstack, halt, hlen]; omega
  dsimp only
  have hop : Opcode.ofByte 0xae = .checkMultiSig false := rfl
  rw [run_opcode (by decide) (by decide)]
  have hmNum : ((UInt8.ofNat (0x50 + sigs.length)).toNat : Int) - 0x50 = sigs.length := by
    rw [hmOp]; push_cast; ring
  have hnNum : ((UInt8.ofNat (0x50 + keys.length)).toNat : Int) - 0x50 = keys.length := by
    rw [hnOp]; push_cast; ring
  simp only [step, dispatch, countOpcode, hpre, hop, Opcode.isDisabled, hexec, execute,
    bind, Except.bind, hcount, List.length_nil, UInt8.reduceToNat, hmNum, hnNum,
    Nat.not_lt_zero, ite_false, Bool.true_and, decide_true, ite_true, Nat.zero_add,
    show ¬ 201 < 1 by omega, List.all_nil, Bool.false_eq_true, hstack, Nat.reduceLT]
  rw [checkMultiSig_eq_ok hsv hm hn rfl (by simp only; omega) ?_ hdummy]
  · simp [checkStackSize, run_nil, halt, encodeBool, show ¬ 1000 < rest.length + 1 by omega]
  · exact hmatch


/-- The script code `OP_CHECKMULTISIG` commits to in `script` when no
`OP_CODESEPARATOR` ran and the signatures are `sigs` (pushed in order, so the
last is on top): under `SigVersion.base`, the script with the canonical push
of each signature removed, the top signature first; otherwise the script. -/
def multisigScriptCode (sigVersion : SigVersion) (script : List UInt8)
    (sigs : List (List UInt8)) : List UInt8 :=
  if sigVersion = .base then
    sigs.reverse.foldl (fun code sig => findAndDelete code (pushEncoding sig)) script
  else script

/-- The multisig script of at most 16 keys of at most 75 bytes is at most
1,219 bytes long. -/
theorem multisigScript_length_le (m : Nat) {keys : List (List UInt8)} (hn : keys.length ≤ 16)
    (hkeys : ∀ key ∈ keys, key.length ≤ 75) : (multisigScript m keys).length ≤ 1219 := by
  have hlen : (keys.flatMap pushEncoding).length ≤ 76 * keys.length := by
    rw [List.length_flatMap]
    have : ∀ key ∈ keys, (pushEncoding key).length ≤ 76 := fun key h => by
      rw [pushEncoding_of_length_le (hkeys key h)]; simp; have := hkeys key h; omega
    calc (keys.map fun key => (pushEncoding key).length).sum
        ≤ (keys.map fun _ => 76).sum := List.sum_le_sum (by simpa using this)
      _ = 76 * keys.length := by simp [Nat.mul_comm]
  simp only [multisigScript, List.length_cons, List.length_append, List.length_nil]
  omega

/-- Under a legacy or witness v0 signature version, the multisig script for
`1 ≤ m ≤ n ≤ 16` keys of at most 75 bytes, run on the stack `sig_m … sig_1
dummy` (top first) above at most 900 more elements, leaves true above those
elements when the dummy is empty under NULLDUMMY, every signature passes the
encoding rule, and the signatures verify in order against a sublist of the
keys under the script code `multisigScriptCode`. -/
theorem eval_multisigScript {flags : Flags} {sigVersion : SigVersion}
    (hsv : sigVersion ≠ .tapscript) (checker : SignatureChecker)
    {keys sigs chosen : List (List UInt8)} {dummy : List UInt8} (rest : List (List UInt8))
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (hroom : rest.length ≤ 900) (hdummy : flags.nullDummy = true → dummy = [])
    (henc : ∀ sig ∈ sigs, checkSignatureEncoding flags sig = .ok ())
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (fun sig key => checker.checkEcdsa sig key
      (multisigScriptCode sigVersion (multisigScript sigs.length keys) sigs) sigVersion = true)
      sigs chosen) :
    eval flags sigVersion checker 0 (multisigScript sigs.length keys)
      (sigs.reverse ++ dummy :: rest) = .ok ([1] :: rest) := by
  have hm : sigs.length ≤ keys.length := hrel.length_eq ▸ hsub.length_le
  have hpre : sigVersion.isPreTapscript = true := by
    cases sigVersion <;> simp_all [SigVersion.isPreTapscript]
  have hsize := multisigScript_length_le sigs.length hn hkeys
  simp only [eval, evalState]
  rw [ite_eq_right (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)]
  obtain ⟨s', hrun, hs'⟩ := run_multisigScript
    (ctx := ⟨flags, sigVersion, checker, multisigScript sigs.length keys⟩)
    (s := ExecState.initial (sigs.reverse ++ dummy :: rest) 0) hpre hsv hm0 hm hn hkeys hroom
    rfl rfl rfl rfl hdummy
    (matchSignatures_of_sublist _ _ (fun sig h => henc sig (List.mem_reverse.mp h))
      hsub.reverse (List.forall₂_reverse_iff.mpr hrel))
  rw [hrun]
  simp [Except.map, hs']

/-! ## Signature removal -/

/-- Removal of the push of a signature of at most 75 bytes that is none of
the keys passes over the pushes of keys of at most 75 bytes. -/
theorem Sighash.findAndDeleteFrom_pushes {sig : List UInt8} (hsig : sig.length ≤ 75)
    (keys : List (List UInt8)) (hkeys : ∀ key ∈ keys, key.length ≤ 75) (hne : sig ∉ keys)
    (rest : List UInt8) :
    Sighash.findAndDeleteFrom (pushEncoding sig) (keys.flatMap pushEncoding ++ rest) =
      keys.flatMap pushEncoding ++ Sighash.findAndDeleteFrom (pushEncoding sig) rest := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    have hkey := hkeys key (by simp)
    have hread : Token.read (UInt8.ofNat key.length) key =
        some (⟨UInt8.ofNat key.length, key⟩, []) := read_directPush hkey
    have e : (key :: keys).flatMap pushEncoding ++ rest =
        UInt8.ofNat key.length :: (key ++ (keys.flatMap pushEncoding ++ rest)) := by
      simp [pushEncoding_of_length_le hkey]
    rw [e, Sighash.findAndDeleteFrom_token_append hread (fun hp => hne (by
        rw [eq_of_pushEncoding_prefix hsig hkey _ (by
          rwa [pushEncoding_of_length_le hkey, List.cons_append])]
        simp)),
      ih (fun x hx => hkeys x (by simp [hx])) (fun h => hne (by simp [h]))]
    simp [pushEncoding_of_length_le hkey]

/-- For `1 ≤ m ≤ 16` and at most 16 keys of at most 75 bytes, removing the
canonical push of a signature of at most 75 bytes that is none of the keys
leaves the multisig script unchanged. -/
theorem findAndDelete_multisigScript {m : Nat} (hm0 : 1 ≤ m) (hm : m ≤ 16)
    {keys : List (List UInt8)} (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    {sig : List UInt8} (hsig : sig.length ≤ 75) (hne : sig ∉ keys) :
    findAndDelete (multisigScript m keys) (pushEncoding sig) = multisigScript m keys := by
  have hmOp : (UInt8.ofNat (0x50 + m)).toNat = 0x50 + m := by simp; omega
  have hnOp : (UInt8.ofNat (0x50 + keys.length)).toNat = 0x50 + keys.length := by simp; omega
  rw [findAndDelete_eq_sighash_findAndDelete, Sighash.findAndDelete]
  have e : multisigScript m keys = UInt8.ofNat (0x50 + m) :: ([] ++ (keys.flatMap pushEncoding ++
      (UInt8.ofNat (0x50 + keys.length) :: ([] ++ (0xae :: ([] ++ [])))))) := by
    simp [multisigScript]
  rw [e, Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by omega) [])
      (not_pushEncoding_prefix_of_lt hsig (by omega) _),
    Sighash.findAndDeleteFrom_pushes hsig keys hkeys hne,
    Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by omega) [])
      (not_pushEncoding_prefix_of_lt hsig (by omega) _),
    Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by decide) [])
      (not_pushEncoding_prefix_of_lt hsig (by decide) _)]
  simp [Sighash.findAndDeleteFrom]

/-- Under the hypotheses of `findAndDelete_multisigScript` for every
signature, removing the pushes of the signatures one after another leaves
the multisig script unchanged. -/
theorem foldl_findAndDelete_multisigScript {m : Nat} (hm0 : 1 ≤ m) (hm : m ≤ 16)
    {keys : List (List UInt8)} (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (sigs : List (List UInt8)) (hsigs : ∀ sig ∈ sigs, sig.length ≤ 75 ∧ sig ∉ keys) :
    sigs.foldl (fun code sig => findAndDelete code (pushEncoding sig)) (multisigScript m keys) =
      multisigScript m keys := by
  induction sigs with
  | nil => rfl
  | cons sig sigs ih =>
    have h := hsigs sig (by simp)
    rw [List.foldl_cons, findAndDelete_multisigScript hm0 hm hn hkeys h.1 h.2]
    exact ih fun x hx => hsigs x (by simp [hx])

/-- Under the hypotheses of `findAndDelete_multisigScript` for every
signature, the multisig script code is the multisig script under every
signature version. -/
theorem multisigScriptCode_multisigScript (sigVersion : SigVersion) {m : Nat} (hm0 : 1 ≤ m)
    (hm : m ≤ 16) {keys : List (List UInt8)} (hn : keys.length ≤ 16)
    (hkeys : ∀ key ∈ keys, key.length ≤ 75) (sigs : List (List UInt8))
    (hsigs : ∀ sig ∈ sigs, sig.length ≤ 75 ∧ sig ∉ keys) :
    multisigScriptCode sigVersion (multisigScript m keys) sigs = multisigScript m keys := by
  unfold multisigScriptCode
  split
  · exact foldl_findAndDelete_multisigScript hm0 hm hn hkeys _
      (fun x hx => hsigs x (List.mem_reverse.mp hx))
  · rfl

/-! ## The script's type -/

/-- A multisig script with at least one key is not a witness program: it is
longer than its second byte plus two. -/
theorem witnessProgram?_multisigScript (m : Nat) {keys : List (List UInt8)}
    (hkeys : ∀ key ∈ keys, key.length ≤ 75) (hne : keys ≠ []) :
    witnessProgram? (multisigScript m keys) = none := by
  obtain ⟨key, keys', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hkey := hkeys key (by simp)
  simp only [multisigScript, List.flatMap_cons, pushEncoding_of_length_le hkey,
    List.cons_append, witnessProgram?]
  rw [ite_eq_right]
  intro h
  have h1 := h.2.2.2
  simp only [List.length_cons, List.length_append, UInt8.toNat_ofNat'] at h1
  omega

/-- A multisig script for `1 ≤ m ≤ 16` is not P2SH. -/
theorem isPayToScriptHash_multisigScript {m : Nat} (hm0 : 1 ≤ m) (hm : m ≤ 16)
    (keys : List (List UInt8)) : isPayToScriptHash (multisigScript m keys) = false := by
  have hmOp : (UInt8.ofNat (0x50 + m)) ≠ 0xa9 := by
    intro h; have := congrArg UInt8.toNat h; simp at this; omega
  have hb : (some (UInt8.ofNat (0x50 + m)) == some (0xa9 : UInt8)) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => hmOp (Option.some.inj h)
  unfold isPayToScriptHash multisigScript
  simp only [List.getElem?_cons_zero, hb, Bool.and_false, Bool.false_and]

end BtcLean.Script
