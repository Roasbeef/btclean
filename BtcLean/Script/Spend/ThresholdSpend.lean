import BtcLean.Script.Spend.ScriptPathSpend
import BtcLean.Consensus.CoinbaseHeight

/-!
  # Threshold tapscripts with any threshold

  `scriptCheck_thresholdTapscript` (`ScriptPathSpend.lean`) proves the
  `k`-of-`n` `OP_CHECKSIGADD` spend complete for `k` from 1 to 16, because
  `thresholdTapscript` pushes `k` with the one-byte opcode `OP_k`. A
  threshold above 16 has no such opcode; Core's script builder
  (`CScript() << k`, `Consensus.pushInt64`) pushes it as its minimal Script
  number bytes after a direct-push length byte. This module defines the
  threshold tapscript with that push, `thresholdTapscriptMinimal`, which is
  `thresholdTapscript` for `k` from 1 to 16
  (`thresholdTapscriptMinimal_eq_thresholdTapscript`), and proves the
  spend complete for every threshold `k` of at least 1.

  No upper bound on `k` is assumed: exactly `k` of the at most 999 elements
  are non-empty signatures, so `k` is at most 999, and its Script number
  is at most two bytes. The rest of the argument is the one in
  `ScriptPathSpend.lean`, with the final push replaced.

  Checked claims:
  * `thresholdTapscriptMinimal_eq_thresholdTapscript`: for `k` from 1 to 16
    the two scripts are the same bytes.
  * `run_pushInt64_nat`: in an executing tapscript branch, the push of a
    number `k` from 1 to `2 ^ 31 - 1` places its minimal encoding on the
    stack and advances the opcode position by one.
  * `run_numEqualThresholdMinimal`: `<k> OP_NUMEQUAL`, with that push, on a
    stack holding exactly the count `k`, finishes the script with the
    single element `[0x01]`.
  * `reflTransGen_passesToken_pushInt64_nat`, `scan_thresholdTapscriptMinimal`:
    the `OP_SUCCESSx` pre-scan of the script finds no success opcode.
  * `executeWitnessScript_thresholdTapscriptMinimal`: tapscript execution
    of the script succeeds when exactly `k` signatures are present, each
    accepted by the checker, and the validation weight is at least `50 * k`.
  * `verifyScript_thresholdTapscriptMinimal`,
    `scriptCheck_thresholdTapscriptMinimal`: a threshold script-path spend
    with exactly `k ≥ 1` signatures, each made with its key's secret over
    the leaf's signature hash, passes `verifyScript` and `scriptCheck`.
-/

namespace BtcLean.Script

open Secp256k1 Secp256k1.Point

/-- The `k`-of-`n` threshold tapscript
`<pk_1> OP_CHECKSIG <pk_2> OP_CHECKSIGADD … <pk_n> OP_CHECKSIGADD <k> OP_NUMEQUAL`
for the first key `first` and the other keys `others` in order, with `k`
pushed as Core's script builder pushes a number (`CScript() << k`,
`Consensus.pushInt64`): `OP_k` for `k` from 1 to 16, and its minimal Script
number bytes after a direct-push length byte above 16. -/
def thresholdTapscriptMinimal (first : List UInt8) (others : List (List UInt8))
    (threshold : Nat) : List UInt8 :=
  singleKeyTapscript first ++ (others.map checkSigAddChunk).flatten ++
    Consensus.pushInt64 threshold ++ [0x9c]

/-- A natural number `k` from 1 to 16 is pushed by `pushInt64` as the
single opcode `OP_k` (`0x50 + k`). -/
theorem pushInt64_nat_of_le {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16) :
    Consensus.pushInt64 k = [UInt8.ofNat (0x50 + k)] := by
  have hsmall : (k : Int) = -1 ∨ (1 ≤ (k : Int) ∧ (k : Int) ≤ 16) := by omega
  rw [Consensus.pushInt64, ite_eq_left hsmall]
  congr 2
  omega

/-- For a threshold `k` from 1 to 16, the threshold tapscript with Core's
number push is the threshold tapscript with `OP_k`. -/
theorem thresholdTapscriptMinimal_eq_thresholdTapscript (first : List UInt8)
    (others : List (List UInt8)) {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16) :
    thresholdTapscriptMinimal first others k = thresholdTapscript first others k := by
  simp [thresholdTapscriptMinimal, thresholdTapscript, pushInt64_nat_of_le hk1 hk16]

/-- A natural number from 1 to `2 ^ 31 - 1` above 16 is pushed by
`pushInt64` as the length of its minimal Script number (at most 4) followed
by those bytes. -/
theorem pushInt64_nat_of_lt {k : Nat} (hk16 : 16 < k) (hk : k < 2 ^ 31) :
    Consensus.pushInt64 k =
      UInt8.ofNat (ScriptNum.encode k).length :: ScriptNum.encode k ∧
      1 ≤ (ScriptNum.encode k).length ∧ (ScriptNum.encode k).length ≤ 4 := by
  have hle : (ScriptNum.encode (k : Int)).length ≤ 4 :=
    ScriptNum.encode_length_le (k := 4) (by
      rw [abs_of_nonneg (by positivity)]; norm_num; exact_mod_cast hk)
  have hpos : 1 ≤ (ScriptNum.encode (k : Int)).length := by
    rcases hl : ScriptNum.encode (k : Int) with _ | ⟨_, _⟩
    · have := ScriptNum.decode_encode (k : Int)
      rw [hl, ScriptNum.decode_nil] at this
      omega
    · simp
  have h₁ : ¬ ((k : Int) = -1 ∨ (1 ≤ (k : Int) ∧ (k : Int) ≤ 16)) := by omega
  have h₀ : (k : Int) ≠ 0 := by omega
  refine ⟨?_, hpos, hle⟩
  simp only [Consensus.pushInt64, h₁, h₀, ite_false, pushEncoding]
  exact ite_eq_left (by omega)

/-- In an executing tapscript branch, running Core's push of a number `k`
from 1 to `2 ^ 31 - 1` followed by `after`, on a state with room for one
more element, is running `after` on the state with `k`'s minimal encoding
pushed and the opcode position advanced by one. -/
theorem run_pushInt64_nat {ctx : Context} (hv : ctx.sigVersion = .tapscript) {k : Nat}
    (hk1 : 1 ≤ k) (hk : k < 2 ^ 31) (after : List UInt8) {s : ExecState}
    (hcond : s.conditions = []) (hroom : s.stack.length + s.altStack.length < 1000) :
    Interpreter.run ctx (Consensus.pushInt64 k ++ after) s =
      Interpreter.run ctx after
        { s with
          stack := ScriptNum.encode k :: s.stack
          opcodePosition := s.opcodePosition + 1 } := by
  by_cases hk16 : k ≤ 16
  · have hpush := pushInt64_nat_of_le hk1 hk16
    have hop : (UInt8.ofNat (0x50 + k)).toNat = 0x50 + k := by
      simp only [UInt8.toNat_ofNat']; omega
    have hread : Token.read (UInt8.ofNat (0x50 + k)) after =
        some (⟨UInt8.ofNat (0x50 + k), []⟩, after) :=
      Interpreter.Token.read_of_lt (by omega) _
    have hnum : Opcode.ofByte (UInt8.ofNat (0x50 + k)) = .pushNumber (k : Int) := by
      rw [Opcode.ofByte_of_smallNumber (by omega) (by omega)]
      congr 1
      omega
    rw [hpush, List.singleton_append, Interpreter.run_cons_of_read _ hread,
      Interpreter.step_tapscript_exec hv (by simp [hcond]) (by simp) (by rw [hnum]; rfl)]
    simp only [hnum, Interpreter.execute, Interpreter.push, bind, Except.bind,
      Interpreter.checkStackSize, List.length_cons]
    rw [ite_eq_right (by omega)]
  · obtain ⟨hpush, hpos, hle⟩ := pushInt64_nat_of_lt (by omega) hk
    have hread := Interpreter.Token.read_append (extra := after)
      (read_directPush (data := ScriptNum.encode k) (by omega))
    rw [List.nil_append] at hread
    have hop : (UInt8.ofNat (ScriptNum.encode (k : Int)).length).toNat =
        (ScriptNum.encode (k : Int)).length := by
      simp only [UInt8.toNat_ofNat']; omega
    rw [hpush, List.cons_append, Interpreter.run_cons_of_read _ hread,
      Interpreter.step_push (by simp only [hop]; omega) (by simp only; omega)
        (by simp [hcond]) hroom]

/-- In an executing tapscript branch with an empty altstack, `<k> OP_NUMEQUAL`
for `k` from 1 to `2 ^ 31 - 1`, with `k` pushed by `pushInt64`, on a stack
holding exactly the count `k`, finishes the script with the single element
`[0x01]`. -/
theorem run_numEqualThresholdMinimal {ctx : Context} (hv : ctx.sigVersion = .tapscript)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < 2 ^ 31) {s : ExecState}
    (hstack : s.stack = [ScriptNum.encode k]) (hcond : s.conditions = [])
    (halt : s.altStack = []) :
    ∃ s', Interpreter.run ctx (Consensus.pushInt64 k ++ [0x9c]) s = .ok s' ∧
      s'.stack = [[1]] := by
  have hread' : Token.read 0x9c [] = some (⟨0x9c, []⟩, []) :=
    Interpreter.Token.read_of_lt (by decide) _
  rw [run_pushInt64_nat hv hk1 hk [0x9c] hcond (by simp [hstack, halt])]
  rw [Interpreter.run_cons_of_read _ hread', Interpreter.step_tapscript_exec hv (by simp [hcond])
    (by simp) rfl]
  simp only [show Opcode.ofByte 0x9c = .numEqual false from rfl, Interpreter.execute,
    Interpreter.binary, hstack, readNumber_encode_nat hk, bind, Except.bind, Bool.false_eq_true,
    ite_false, Interpreter.boolNumber, ite_true, Interpreter.checkStackSize, List.length_cons,
    List.length_nil]
  rw [ite_eq_right (by simp [halt])]
  simp only [Interpreter.run_nil, hcond, List.isEmpty_nil, ite_true]
  exact ⟨_, rfl, by simp only [List.cons.injEq, and_true]; decide +kernel⟩

/-- Core's push of a number `k` from 1 to `2 ^ 31 - 1` is one ordinary token
for the `OP_SUCCESSx` pre-scan. -/
theorem reflTransGen_passesToken_pushInt64_nat {k : Nat} (hk1 : 1 ≤ k) (hk : k < 2 ^ 31) :
    Relation.ReflTransGen OpSuccessScan.PassesToken (Consensus.pushInt64 k) [] := by
  by_cases hk16 : k ≤ 16
  · rw [pushInt64_nat_of_le hk1 hk16]
    have hop : (UInt8.ofNat (0x50 + k)).toNat = 0x50 + k := by
      simp only [UInt8.toNat_ofNat']; omega
    refine Relation.ReflTransGen.single ⟨?_, _, Interpreter.Token.read_of_lt (by omega) _⟩
    simp only [isOpSuccess, hop, decide_eq_false_iff_not]
    omega
  · obtain ⟨hpush, hpos, hle⟩ := pushInt64_nat_of_lt (by omega) hk
    rw [hpush]
    have hop : (UInt8.ofNat (ScriptNum.encode (k : Int)).length).toNat =
        (ScriptNum.encode (k : Int)).length := by
      simp only [UInt8.toNat_ofNat']; omega
    refine Relation.ReflTransGen.single ⟨?_, _, read_directPush (by omega)⟩
    simp only [isOpSuccess, hop, decide_eq_false_iff_not]
    omega

/-- The BIP342 `OP_SUCCESSx` pre-scan of the threshold tapscript with Core's
number push, for 32-byte keys and a threshold from 1 to `2 ^ 31 - 1`, reads
the whole script and finds no success opcode. -/
theorem scan_thresholdTapscriptMinimal {first : List UInt8} {others : List (List UInt8)}
    {k : Nat} (hfirst : first.length = 32) (hothers : ∀ pubkey ∈ others, pubkey.length = 32)
    (hk1 : 1 ≤ k) (hk : k < 2 ^ 31) :
    OpSuccessScan.scan (thresholdTapscriptMinimal first others k) = .exhausted := by
  rw [OpSuccessScan.scan_eq_iff]
  refine ⟨[], ?_, trivial⟩
  have hchain : Relation.ReflTransGen OpSuccessScan.PassesToken
      (others.map checkSigAddChunk).flatten [] := by
    induction others with
    | nil => exact .refl
    | cons pubkey others ih =>
      exact reflTransGen_passesToken_append_nil
        (reflTransGen_passesToken_push32 (hothers _ List.mem_cons_self) (by decide) (by decide))
        (ih fun e he => hothers e (List.mem_cons_of_mem _ he))
  have hnumEqual : Relation.ReflTransGen OpSuccessScan.PassesToken [0x9c] [] :=
    Relation.ReflTransGen.single ⟨by decide, _, Interpreter.Token.read_of_lt (by decide) _⟩
  exact reflTransGen_passesToken_append_nil
    (reflTransGen_passesToken_append_nil
      (reflTransGen_passesToken_append_nil
        (reflTransGen_passesToken_push32 hfirst (by decide) (by decide)) hchain)
      (reflTransGen_passesToken_pushInt64_nat hk1 hk)) hnumEqual

/-- Tapscript execution of the `k`-of-`n` threshold tapscript with Core's
number push, for 32-byte keys and any `k` of at least 1, on the initial
stack of one signature per key (the first key's on top, then the others in
key order), succeeds when: at most 999 keys are given;
every signature is empty, or is at most 520 bytes and the checker's Schnorr
answer for it under its key at code-separator position `0xFFFFFFFF` is
success; exactly `k` signatures are non-empty; and the validation weight is
at least `50 * k`. -/
theorem executeWitnessScript_thresholdTapscriptMinimal (flags : Flags)
    {checker : SignatureChecker} {validationWeight : Int} {first : List UInt8 × List UInt8}
    {pairs : List (List UInt8 × List UInt8)} {k : Nat} (hk1 : 1 ≤ k)
    (hkeys : ∀ p ∈ first :: pairs, p.1.length = 32)
    (hsigs : ∀ p ∈ first :: pairs,
      p.2 = [] ∨ (p.2.length ≤ 520 ∧ checker.checkSchnorr p.2 p.1 0xFFFFFFFF = .ok ()))
    (hcount : (first :: pairs).countP (fun p => !p.2.isEmpty) = k)
    (hn : pairs.length < 999) (hweight : 50 * (k : Int) ≤ validationWeight) :
    executeWitnessScript flags .tapscript checker validationWeight
      (thresholdTapscriptMinimal first.1 (pairs.map Prod.fst) k)
      (first.2 :: pairs.map Prod.snd) = .ok () := by
  have hkn : k ≤ pairs.length + 1 := by
    rw [← hcount]
    exact List.countP_le_length.trans (by simp)
  have hk : k < 2 ^ 31 := by omega
  let ctx : Context := ⟨flags, .tapscript, checker,
    thresholdTapscriptMinimal first.1 (pairs.map Prod.fst) k⟩
  have hsigs' : ∀ p ∈ first :: pairs, p.2 = [] ∨ ctx.checker.checkSchnorr p.2 p.1 0xFFFFFFFF =
      .ok () := fun p hp => (hsigs p hp).imp id And.right
  rw [List.countP_cons] at hcount
  obtain ⟨s₁, hrun₁, hstack₁, hcond₁, halt₁, hcs₁, hweight₁⟩ :=
    run_checkSigChunk (ctx := ctx) (s := ExecState.initial (first.2 :: pairs.map Prod.snd)
      validationWeight) (rest := pairs.map Prod.snd) rfl
      ((pairs.map fun p => checkSigAddChunk p.1).flatten ++ (Consensus.pushInt64 k ++ [0x9c]))
      (hkeys first List.mem_cons_self) (hsigs' first List.mem_cons_self) rfl rfl rfl rfl
      (by simp [ExecState.initial]; omega)
      (by simp only [ExecState.initial]; split <;> rename_i h <;> simp [h] at hcount <;> omega)
  have hb : (if first.2 = [] then 0 else 1) = (if (!first.2.isEmpty) = true then 1 else 0) := by
    cases first.2 <;> simp
  obtain ⟨s₂, hrun₂, hstack₂, hcond₂, halt₂, hcs₂, -⟩ :=
    run_checkSigAddChain (ctx := ctx) rfl (Consensus.pushInt64 k ++ [0x9c]) pairs
      (if first.2 = [] then 0 else 1) [] s₁
      (fun p hp => hkeys p (List.mem_cons_of_mem _ hp))
      (fun p hp => hsigs' p (List.mem_cons_of_mem _ hp)) (by rw [hstack₁, List.append_nil])
      hcond₁ halt₁
      hcs₁ (by simp [hstack₁]; omega) (by split <;> omega)
      (by
        rw [hweight₁, ExecState.initial]
        simp only
        split <;> rename_i h <;> simp [h] at hcount <;> omega)
  obtain ⟨s₃, hrun₃, hstack₃⟩ := run_numEqualThresholdMinimal (ctx := ctx) rfl hk1 hk
    (s := s₂) (by rw [hstack₂, hb, Nat.add_comm, hcount]) hcond₂ halt₂
  have heval : eval flags .tapscript checker validationWeight
      (thresholdTapscriptMinimal first.1 (pairs.map Prod.fst) k)
        (first.2 :: pairs.map Prod.snd) = .ok [[1]] := by
    simp only [eval, evalState, SigVersion.isPreTapscript, Bool.false_and, Bool.false_eq_true,
      ite_false]
    change (Interpreter.run ctx _ _).map _ = _
    have hbytes : thresholdTapscriptMinimal first.1 (pairs.map Prod.fst) k =
        singleKeyTapscript first.1 ++ ((pairs.map fun p => checkSigAddChunk p.1).flatten ++
          (Consensus.pushInt64 k ++ [0x9c])) := by
      simp [thresholdTapscriptMinimal, List.append_assoc, Function.comp_def]
    rw [hbytes, hrun₁]
    rw [hrun₂, hrun₃]
    simp [Except.map, hstack₃]
  have hsize : ∀ e ∈ first.2 :: pairs.map Prod.snd, e.length ≤ 520 := by
    intro e he
    rw [← List.map_cons] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    rcases hsigs p hp with h | h
    · simp [h]
    · exact h.1
  have hfirst := hkeys first List.mem_cons_self
  have hothers : ∀ pubkey ∈ pairs.map Prod.fst, pubkey.length = 32 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact hkeys p (List.mem_cons_of_mem _ hp)
  have hlen : ¬ 1000 < (first.2 :: pairs.map Prod.snd).length := by simp; omega
  have hany : (first.2 :: pairs.map Prod.snd).any (fun e => 520 < e.length) = false := by
    rw [List.any_eq_false]
    intro e he
    have := hsize e he
    simp only [decide_eq_true_eq]
    omega
  simp only [executeWitnessScript, scan_thresholdTapscriptMinimal hfirst hothers hk1 hk, hlen,
    hany, heval]
  simp [castToBool]

/-- Under WITNESS and TAPROOT, let `script` be the `k`-of-`n` threshold
tapscript `<pk_1> OP_CHECKSIG <pk_2> OP_CHECKSIGADD … <pk_n> OP_CHECKSIGADD
<k> OP_NUMEQUAL`, with `k` pushed by Core's script builder, for the keys of
`first :: pairs` (each 32 bytes, at most 999 of them) and any `k` of at
least 1, each key paired with its witness element. Let the internal secret
key `d'` lie in `[1, n-1]`, and take a merkle path of at most 128 elements
of 32 bytes each such that tweaking the x-only key of `d'⋅G` towards the
root computed from the script's tapscript leaf and the path gives the
output key `q` with parity `odd`. Spending `OP_1 <q>` with an empty
scriptSig and the witness made of the elements (the last key's first, the
first key's last), the script, and the control block built with `odd`, the
internal key and the path, succeeds when exactly `k` elements are non-empty
and each non-empty element is a signature: its key is `d⋅G` for some `d`,
the BIP341 hash-type rule splits it into `hashType` and `body`, the
signature hash for `hashType` with no annex and the leaf's BIP342 extension
(key version 0, code-separator position `0xFFFFFFFF`) is `sighash`, and
`body` is the BIP340 signature of `sighash` with `d`. -/
theorem verifyScript_thresholdTapscriptMinimal {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {d' : Nat} {script : List UInt8}
    {first : List UInt8 × List UInt8} {pairs : List (List UInt8 × List UInt8)} {k : Nat}
    {path : List (List UInt8)} {odd : Bool} {q : List UInt8}
    (hscript : script = thresholdTapscriptMinimal first.1 (pairs.map Prod.fst) k)
    (hk1 : 1 ≤ k) (hn : pairs.length < 999)
    (hkeys : ∀ p ∈ first :: pairs, p.1.length = 32)
    (hsigned : ∀ p ∈ first :: pairs, p.2 = [] ∨
      ∃ d nonce hashType body sighash, p.1 = serializeXOnly (smul d generator) ∧
        SpendContext.schnorrHashType p.2 = some (hashType, body) ∧
        Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType none
          (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
                  codeSeparatorPosition := 0xFFFFFFFF }) = some sighash ∧
        Schnorr.signWithNonce d nonce sighash.bytes = some body)
    (hcount : (first :: pairs).countP (fun p => !p.2.isEmpty) = k)
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q)) :
    verifyScript flags ctx [] (0x51 :: 0x20 :: q)
      ((first.2 :: pairs.map Prod.snd).reverse ++ [script, Taproot.ControlBlock.build
        tapscriptLeafVersion odd (serializeXOnly (smul d' generator)) path]) = .ok () := by
  obtain ⟨hlen, htrue⟩ := tweakPubKey_length_castToBool hd0 hdn htweak
  rw [verifyScript_eq_verifyTaproot hwitness htaproot ctx hlen htrue,
    verifyTaproot_scriptPath_build flags ctx hpath hdepth htweak]
  have hsigs : ∀ p ∈ first :: pairs, p.2 = [] ∨ (p.2.length ≤ 520 ∧
      (ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script))).checkSchnorr
        p.2 p.1 0xFFFFFFFF = .ok ()) := by
    intro p hp
    rcases hsigned p hp with
      h | ⟨d, nonce, hashType, body, sighash, hkey, hsplit, hsighash, hsig⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_⟩
      · rcases schnorrHashType_length hsplit with h | h <;> omega
      · rw [hkey]
        exact signatureChecker_checkSchnorr_signWithNonce ctx hsplit hsighash hsig
  have hlong : ∀ e ∈ first.2 :: pairs.map Prod.snd, e = [] ∨ 64 ≤ e.length := by
    intro e he
    rw [← List.map_cons] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    rcases hsigned p hp with h | ⟨_, _, _, _, _, _, hsplit, _, _⟩
    · exact Or.inl h
    · rcases schnorrHashType_length hsplit with h | h <;> omega
  have hcount' : (first.2 :: pairs.map Prod.snd).countP (fun e => !e.isEmpty) = k := by
    rw [← List.map_cons, List.countP_map]
    exact hcount
  have hweight := countP_mul_le_sum_length hlong
  have hsum := sum_length_le_witnessSerializedSize ((first.2 :: pairs.map Prod.snd).reverse ++
    [script, Taproot.ControlBlock.build tapscriptLeafVersion odd
      (serializeXOnly (smul d' generator)) path])
  simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse] at hsum
  rw [hcount'] at hweight
  subst hscript
  exact executeWitnessScript_thresholdTapscriptMinimal flags hk1 hkeys hsigs hcount hn
    (by omega)

/-- Under WITNESS and TAPROOT, input `i` of `tx`, spending coin `i` of the
coin list `coins` (one coin per input), passes `scriptCheck` when: the
input's scriptSig is empty; the coin's scriptPubKey is `OP_1 <q>`, where `q`
(with parity `odd`) is the output key `tweakPubKey` gives for the internal
key `d'⋅G` (with `d'` in `[1, n-1]`) and the root computed from the
threshold tapscript `script`, with `k` pushed by Core's script builder, for
the keys of `first :: pairs` and `k`, and a merkle path of at most 128
elements of 32 bytes each; the input's witness is the elements of
`first :: pairs` in reverse, the script, and the control block built from
`odd`, the internal key and the path; and the conditions of
`verifyScript_thresholdTapscriptMinimal` on keys, threshold and signatures
hold for the signature hash over the coins' outputs. -/
theorem scriptCheck_thresholdTapscriptMinimal {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d' : Nat} {script : List UInt8}
    {first : List UInt8 × List UInt8} {pairs : List (List UInt8 × List UInt8)} {k : Nat}
    {path : List (List UInt8)} {odd : Bool} {q : List UInt8}
    (hscript : script = thresholdTapscriptMinimal first.1 (pairs.map Prod.fst) k)
    (hk1 : 1 ≤ k) (hn : pairs.length < 999)
    (hkeys : ∀ p ∈ first :: pairs, p.1.length = 32)
    (hsigned : ∀ p ∈ first :: pairs, p.2 = [] ∨
      ∃ d nonce hashType body sighash, p.1 = serializeXOnly (smul d generator) ∧
        SpendContext.schnorrHashType p.2 = some (hashType, body) ∧
        Sighash.taproot (coins.map Coin.output) tx i hashType none
          (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
                  codeSeparatorPosition := 0xFFFFFFFF }) = some sighash ∧
        Schnorr.signWithNonce d nonce sighash.bytes = some body)
    (hcount : (first :: pairs).countP (fun p => !p.2.isEmpty) = k)
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hscriptSig : input.scriptSig.code.val = [])
    (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q)
    (hwitnessStack : tx.inputWitness i = (first.2 :: pairs.map Prod.snd).reverse ++
      [script, Taproot.ControlBlock.build tapscriptLeafVersion odd
        (serializeXOnly (smul d' generator)) path]) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitnessStack,
    verifyScript_thresholdTapscriptMinimal hwitness htaproot ⟨coins.map Coin.output, i, tx⟩
      hscript hk1 hn hkeys hsigned hcount hd0 hdn hpath hdepth htweak]
  rfl

end BtcLean.Script
