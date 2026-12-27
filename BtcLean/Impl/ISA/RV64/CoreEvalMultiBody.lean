import BtcLean.Impl.ISA.RV64.CoreEvalMultiEnd
import BtcLean.Impl.ISA.RV64.CoreEvalMultiMatch
import BtcLean.Impl.ISA.Spend.StatusCode

/-!
  # CHECKMULTISIG after its counts on RV64

  Checked claims:
  * `bodyPhase`: with good counts and enough elements the handler ends as
    the rule of the reference says. This includes the error for a bad DER
    signature, the rule about the dummy element, and the VERIFY form.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Spend (matched signedCode signedCode_length)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first : Memory} {cell old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n keys sigs room outCap b : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {ctx : CheckContext} {c : Context}
  {verify : Bool} {r : Nat → Word} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The local variables in registers during the walk. -/
theorem walkHold (h : Regs (walkLive E b) r) : EvalHold E r := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := walkLive_all h
  simp only [EvalHold, EvalCall.live, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩

/-- What the reference does after the match. The dummy element is the one
below the signatures. -/
def Finish (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall) (mine : List (Word × Nat)) (k n : Nat)
    (c : Context) (verify : Bool) (dummy : List UInt8) (rest : List (List UInt8)) :
    Except Script.ScriptError Bool → Prop
  | .error e => Failing p H lib post S base start E mine k (Spend.statusCode e).toNat
  | .ok ok => if c.flags.nullDummy = true ∧ dummy ≠ [] then
        Failing p H lib post S base start E mine k 27
      else Ending p H lib post S base start E mine k n verify ok rest

/-- The handler after the counts. -/
theorem bodyPhase (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (helpers : StackHelpers p base) (answers : Answers p H S base)
    (checker : c.checker = ctx.spendChecker.signatureChecker none none)
    (ph : Phase p H lib S base start cell E mine (k + 402) first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx c.flags c.sigVersion)
    (within : E.separator ≤ E.code.length) (few : keys ≤ 20) (good : sigs ≤ keys)
    (enough : keys + 3 + sigs ≤ rows.length)
    (dropAt : readLE first (E.sp + 168#64) 8 = word (keys + 2))
    (counts : Cells first E.sp (countHeld keys sigs))
    (totalAt : readLE first (E.sp + 184#64) 4 = word (keys + 3 + sigs))
    (opcode : readLE first (E.sp + 204#64) 4 = codeOf verify)
    (pc : u.pc = evalEntry + 10482) (mem : u.mem = first)
    (live : Regs (bodyLive E (out + word (24 * rows.length))) u.regs) (r13 : u.regs 13 = out)
    (r14 : u.regs 14 = out) (r16 : u.regs 16 = word sigs)
    (next : Finish p H lib post S base start E mine k n c verify
      (rows[rows.length - (keys + 3 + sigs)]'(by omega)).bytes
      ((stackItems rows).drop (keys + sigs + 3)) (matched E.scriptCode c rows keys sigs)) :
    Served p lib post u := by
  have short : (signedCode E.scriptCode c.sigVersion rows keys sigs).length < 2 ^ 30 := by
    have := ph.fixed.short ph.notTap
    have : E.scriptCode.length = E.code.length - E.separator := List.length_drop
    have := signedCode_length (code := E.scriptCode) (version := c.sigVersion) (rows := rows)
      (keys := keys) (sigs := sigs)
    omega
  refine matchPhase sha secp faithful checker ph spend within few good enough counts totalAt pc mem
    live r13 r14 r16 (fun ok eq v d cap pc live mid => ?_)
    (fun eq d cap v b pc live status mid => ?_)
  · rw [eq] at next
    have drop := (ph.slot mid.keeps (o := 168#64) (i := 8) (by decide)).trans dropAt
    have opcode1 := (ph.slot mid.keeps (o := 204#64) (i := 4) (by decide)).trans opcode
    refine cleanPhase (total := keys + 1 + sigs) ph.fixed (mid.stage ph.fixed ph.stage) mid.script
      spend.flagsArg drop (by omega) pc
      (by rwa [show keys + 1 + sigs + 1 = keys + 2 + sigs by omega]) (by omega) (by omega)
      fun w pc live _ r26 stage script opcode2 => ?_
    have split : rows.take (rows.length - (keys + 1 + sigs + 1)) =
        rows.take (rows.length - (keys + 3 + sigs)) ++
          [rows[rows.length - (keys + 3 + sigs)]'(by omega)] := by
      rw [show rows.length - (keys + 1 + sigs + 1) = rows.length - (keys + 3 + sigs) + 1 by omega]
      exact (List.take_concat_get' _ _ _).symm
    have length : (rows.take (rows.length - (keys + 3 + sigs))).length =
        rows.length - (keys + 3 + sigs) := by simp
    have rest : stackItems (rows.take (rows.length - (keys + 3 + sigs))) =
        (stackItems rows).drop (keys + sigs + 3) := by
      simp only [stackItems, List.map_take, List.reverse_take, List.length_map]
      congr 1
      omega
    rw [split] at stage
    refine endPhase helpers answers ph.fixed spend.flagsArg stage (.of script short)
      (opcode2.trans opcode1) pc live (r26.trans ?_) (by rw [rest]; exact next)
    rw [length]
    congr 3
    omega
  · rw [eq] at next
    exact failPhase ph.fixed (mid.fewer.stage ph.fixed ph.stage) (.of mid.script short) pc
      (walkHold live) status next

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
